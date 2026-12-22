module

public import CofactorCoverage
public import GapRangeSecant
public import BridgeCore
public import Mathlib.Data.Nat.Prime.Basic
public import SplitDenominators

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def refinedP : Nat := 1219463120 * 2^1719 + 1
def refinedQ : Nat := (refinedP^2+1)/2
def refinedZ : Nat := refinedP^2
def refinedU : Nat := 2718*refinedZ/1000
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem refinedPair (xs : List Nat)
    (hp : refinedP.Prime) (hq : refinedQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ refinedU) :
      refinedZ ∉ xs ∧ refinedZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue refinedP 1 2 1 2 xs
      hp.one_lt (pp _ hp) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    simpa [refinedZ] using h
  · have h := absent_of_initial_cofactor_residue refinedQ 0 60 2 5 xs
      hq.one_lt (pp _ hq) hg hpos he
      (by
        intro d hd
        exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel)
      (by decide +kernel)
    have e : refinedQ^1*2 = refinedZ+1 := by decide +kernel
    rw [e] at h
    exact h
private theorem range_secant_blocks (a k n : Nat) :
    unitSum (List.range' a (k*n)) =
      ((List.range n).map (fun i => unitSum (List.range' (a+k*i) k))).sum := by
  induction n with
  | zero => simp [unitSum]
  | succ n ih =>
    rw [Nat.mul_succ, ← List.range'_append, unitSum_append, ih, List.range_succ,
      List.map_append, List.sum_append]
    simp
private def padA : Nat := refinedZ+1
private def padK : Nat := (refinedU-refinedZ+127)/128
private def padBound (i : Nat) : ℚ :=
  let a := padA + padK*i
  let b := a+padK-1
  (padK:ℚ)*((a:ℚ)+b)/(2*(a:ℚ)*b)
private def padPrice (i : Nat) : Nat := ([13332995, 13157558, 12986678, 12820179, 12657896, 12499670, 12345351, 12194797, 12047870, 11904442, 11764388, 11627592, 11493941, 11363327, 11235649, 11110808, 10988711, 10869268, 10752394, 10638006, 10526027, 10416381, 10308996, 10203802, 10100734, 9999727, 9900720, 9803654, 9708473, 9615123, 9523551, 9433706, 9345541, 9259009, 9174065, 9090664, 9008767, 8928332, 8849321, 8771696, 8695421, 8620461, 8546782, 8474353, 8403140, 8333115, 8264247, 8196508, 8129870, 8064307, 7999793, 7936303, 7873813, 7812300, 7751740, 7692112, 7633394, 7575566, 7518608, 7462499, 7407222, 7352758, 7299089, 7246197, 7194067, 7142681, 7092025, 7042082, 6992837, 6944276, 6896385, 6849150, 6802558, 6756595, 6711250, 6666508, 6622360, 6578792, 6535794, 6493355, 6451462, 6410107, 6369279, 6328968, 6289164, 6249857, 6211038, 6172699, 6134830, 6097423, 6060470, 6023961, 5987890, 5952249, 5917029, 5882223, 5847825, 5813826, 5780221, 5747001, 5714162, 5681695, 5649596, 5617857, 5586473, 5555437, 5524745, 5494389, 5464366, 5434669, 5405292, 5376232, 5347483, 5319039, 5290896, 5263050, 5235495, 5208227, 5181242, 5154535, 5128102, 5101938, 5076040, 5050404, 5025026, 4999901, 4975026, 4950397] : List Nat)[i]?.getD 0
private theorem padPrice_bound (i : Nat) (hi : i ∈ List.range 128) :
    padBound i ≤ (padPrice i : ℚ) / 1000000000 := by
  let a := padA+padK*i
  let b := a+padK-1
  have ha : 0 < a := lt_of_lt_of_le (by decide +kernel : 0 < padA) (Nat.le_add_right _ _)
  have hb : 0 < b := by
    have hk : 0 < padK := by decide +kernel
    dsimp [b]
    omega
  have h : 1000000000*padK*(a+b) ≤ padPrice i*(2*a*b) := by
    have hi' := List.mem_range.mp hi
    have cert : ∀ j ∈ List.range 128, 1000000000*padK*((padA+padK*j)+(padA+padK*j+padK-1)) ≤
        padPrice j*(2*(padA+padK*j)*(padA+padK*j+padK-1)) := by decide +kernel
    exact cert i hi
  change (padK:ℚ)*((a:ℚ)+b)/(2*(a:ℚ)*b) ≤ (padPrice i:ℚ)/1000000000
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by decide : (0:ℚ)<2) (by exact_mod_cast ha)) (by exact_mod_cast hb)) (by decide : (0:ℚ)<1000000000)).2
  have h' : (1000000000:ℚ)*padK*((a:ℚ)+b) ≤ (padPrice i:ℚ)*(2*(a:ℚ)*b) := by exact_mod_cast h
  linarith only [show (padK:ℚ)*((a:ℚ)+b)*1000000000 = 1000000000*padK*((a:ℚ)+b) by ring,h']

private theorem padded_mass : unitSum (List.range' padA (padK*128)) < 1 := by
  rw [range_secant_blocks]
  have h : ∀ is : List Nat, (∀ i ∈ is, i ∈ List.range 128) →
      (is.map (fun i => unitSum (List.range' (padA+padK*i) padK))).sum ≤
      (is.map (fun i => (padPrice i:ℚ)/1000000000)).sum := by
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

theorem refinedWindow (hp : refinedP.Prime) (hq : refinedQ.Prime) :
    intervalExcluded (refinedZ+2) refinedU := by
  intro xs M hx hm hmax hlo hhi
  obtain ⟨hlen,hpos,hg,he⟩ := hx
  have hp' : ∀ d ∈ xs, 0 < d := fun d hd => by have := hpos d hd; omega
  have hs := (unitSum_one_iff xs hp').mpr he
  obtain ⟨h0,h1⟩ := refinedPair xs hp hq hg hp' he
    (fun d hd => (hmax d hd).trans hhi)
  by_cases hl : ∃ x ∈ xs, x < refinedZ
  · exact no_internal_two_omissions xs _ hg hl ⟨M,hm,by omega⟩ h0 h1
  · have hpad : refinedU < padA + padK*128 := by decide +kernel
    have hsub : ∀ x ∈ xs, x ∈ List.range' padA (padK*128) := by
      intro x hx
      have e : refinedZ ≤ x := by
        by_contra H
        exact hl ⟨x,hx,by omega⟩
      have ne : x ≠ refinedZ := fun ee => h0 (ee ▸ hx)
      have hi : x ≤ refinedU := (hmax x hx).trans hhi
      have le : padA ≤ x := by dsimp [padA]; omega
      exact List.mem_range'.mpr ⟨x-padA,by omega,by omega⟩
    have hw := rat_weighted_domination (fun n => (1:ℚ)/(n:ℚ)) xs _
      (smallGaps_nodup _ hg) hsub (fun n => div_nonneg (by decide) (Nat.cast_nonneg n))
    change unitSum xs ≤ unitSum (List.range' padA (padK*128)) at hw
    have hlt := lt_of_le_of_lt hw padded_mass
    exact (lt_irrefl (1:ℚ)) (hs ▸ hlt)

def refinedOld : Nat := 8*refinedZ/3
theorem refinedStrict : refinedOld < refinedU := by decide +kernel
theorem refinedJoin (hp : refinedP.Prime) (hq : refinedQ.Prime)
    (prior : intervalExcluded 2 refinedOld) : intervalExcluded 2 refinedU :=
  intervalExcluded_join _ _ _ _ prior (refinedWindow hp hq) (by decide +kernel)
#print axioms refinedJoin
#print axioms refinedStrict
end Erdos287
