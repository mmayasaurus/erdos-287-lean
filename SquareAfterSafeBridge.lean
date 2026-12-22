module

public import SquareAfterSafe
public import SplitDenominators

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem range_secant_blocks (a k n : Nat) :
    unitSum (List.range' a (k*n)) =
      ((List.range n).map (fun i => unitSum (List.range' (a+k*i) k))).sum := by
  induction n with
  | zero => simp [unitSum]
  | succ n ih =>
    rw [Nat.mul_succ, ← List.range'_append, unitSum_append, ih, List.range_succ,
      List.map_append, List.sum_append]
    simp
private def padA : Nat := afterSafeZ+1
private def padK : Nat := (afterSafeU-afterSafeZ+7)/8
private def padBound (i : Nat) : ℚ :=
  let a := padA + padK*i
  let b := a+padK-1
  (padK:ℚ)*((a:ℚ)+b)/(2*(a:ℚ)*b)
private def padPrice (i : Nat) : Nat := ([1904,1598,1377,1210,1079,974,887,815] : List Nat)[i]?.getD 0
private theorem padPrice_bound (i : Nat) (hi : i ∈ List.range 8) :
    padBound i ≤ (padPrice i : ℚ) / 10000 := by
  let a := padA+padK*i
  let b := a+padK-1
  have ha : 0 < a := lt_of_lt_of_le (by decide +kernel : 0 < padA) (Nat.le_add_right _ _)
  have hb : 0 < b := by
    have hk : 0 < padK := by decide +kernel
    dsimp [b]
    omega
  have h : 10000*padK*(a+b) ≤ padPrice i*(2*a*b) := by
    have hi' := List.mem_range.mp hi
    have cert : ∀ j ∈ List.range 8, 10000*padK*((padA+padK*j)+(padA+padK*j+padK-1)) ≤
        padPrice j*(2*(padA+padK*j)*(padA+padK*j+padK-1)) := by decide +kernel
    exact cert i hi
  change (padK:ℚ)*((a:ℚ)+b)/(2*(a:ℚ)*b) ≤ (padPrice i:ℚ)/10000
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by decide : (0:ℚ)<2) (by exact_mod_cast ha)) (by exact_mod_cast hb)) (by decide : (0:ℚ)<10000)).2
  have h' : (10000:ℚ)*padK*((a:ℚ)+b) ≤ (padPrice i:ℚ)*(2*(a:ℚ)*b) := by exact_mod_cast h
  linarith only [show (padK:ℚ)*((a:ℚ)+b)*10000 = 10000*padK*((a:ℚ)+b) by ring,h']

private theorem padded_mass : unitSum (List.range' padA (padK*8)) < 1 := by
  rw [range_secant_blocks]
  have h : ∀ is : List Nat, (∀ i ∈ is, i ∈ List.range 8) →
      (is.map (fun i => unitSum (List.range' (padA+padK*i) padK))).sum ≤
      (is.map (fun i => (padPrice i:ℚ)/10000)).sum := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro hh
      simp only [List.map_cons,List.sum_cons]
      have ha : 0 < padA+padK*i := lt_of_lt_of_le (by decide +kernel : 0 < padA) (Nat.le_add_right _ _)
      exact add_le_add ((range_secant _ _ ha (by decide +kernel)).trans (padPrice_bound i (hh i (by simp))))
        (ih (fun j hj => hh j (by simp [hj])))
  apply lt_of_le_of_lt (h _ (fun _ hh => hh))
  decide +kernel

theorem afterSafeWindow (hp : afterSafeP.Prime) (hq : afterSafeQ.Prime) :
    intervalExcluded (afterSafeZ+2) afterSafeU := by
  intro xs M hx hm hmax hlo hhi
  obtain ⟨hlen,hpos,hg,he⟩ := hx
  have hp' : ∀ d ∈ xs, 0 < d := fun d hd => by have := hpos d hd; omega
  have hs := (unitSum_one_iff xs hp').mpr he
  obtain ⟨h0,h1⟩ := afterSafePair xs hp hq hg hp' he
    (fun d hd => (hmax d hd).trans hhi)
  by_cases hl : ∃ x ∈ xs, x < afterSafeZ
  · exact no_internal_two_omissions xs _ hg hl ⟨M,hm,by omega⟩ h0 h1
  · have hpad : afterSafeU < padA + padK*8 := by decide +kernel
    have hsub : ∀ x ∈ xs, x ∈ List.range' padA (padK*8) := by
      intro x hx
      have e : afterSafeZ ≤ x := by
        by_contra H
        exact hl ⟨x,hx,by omega⟩
      have ne : x ≠ afterSafeZ := fun ee => h0 (ee ▸ hx)
      have hi : x ≤ afterSafeU := (hmax x hx).trans hhi
      have le : padA ≤ x := by dsimp [padA]; omega
      exact List.mem_range'.mpr ⟨x-padA,by omega,by omega⟩
    have hw := rat_weighted_domination (fun n => (1:ℚ)/(n:ℚ)) xs _
      (smallGaps_nodup _ hg) hsub (fun n => div_nonneg (by decide) (Nat.cast_nonneg n))
    change unitSum xs ≤ unitSum (List.range' padA (padK*8)) at hw
    have hlt := lt_of_le_of_lt hw padded_mass
    exact (lt_irrefl (1:ℚ)) (hs ▸ hlt)


def previousSafeLimit : Nat := 8*(2*(1040646007*2^3466+1))/3
theorem afterSafeVerified : intervalExcluded (afterSafeZ+2) afterSafeU :=
  afterSafeWindow afterSafeP_prime afterSafeQ_prime
theorem afterSafeOverlap : afterSafeZ+2 ≤ previousSafeLimit+1 := by decide +kernel
theorem afterSafeExtends : previousSafeLimit < afterSafeU := by decide +kernel
theorem afterSafeDyadicLimit : 4*2^3497-1 ≤ afterSafeU := by decide +kernel
theorem afterSafeJoin (prior : intervalExcluded 2 previousSafeLimit) :
    intervalExcluded 2 afterSafeU :=
  intervalExcluded_join _ _ _ _ prior afterSafeVerified afterSafeOverlap
#print axioms afterSafeVerified
#print axioms afterSafeJoin
#print axioms afterSafeDyadicLimit
end Erdos287
