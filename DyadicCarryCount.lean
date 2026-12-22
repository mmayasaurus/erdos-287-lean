module

public import DyadicCarry
public import Harmonic
public import DyadicPairPropagation

@[expose] public section

namespace Erdos287

def layerCount (xs : List Nat) (p : Nat → Bool) := (xs.filter p).length

/-- For genuine power-of-two ratios, lower layers contribute zero.
The middle signed term is recovered from the residue of the odd part. -/
theorem layer_counts_supply_mod8 (xs : List Nat) (h u : Nat → Nat)
    (hkind : ∀ d ∈ xs, h d = 1 ∨ h d = 2 ∨ h d = 4 ∨ h d % 8 = 0)
    (hu : ∀ d ∈ xs, u d % 2 = 1) :
    (xs.map (fun d => h d * u d)).sum % 8 =
    ((xs.map (fun d => if h d = 1 then u d else 0)).sum +
      2*layerCount xs (fun d => decide (h d = 2 ∧ u d%4 = 1)) +
      6*layerCount xs (fun d => decide (h d = 2 ∧ u d%4 = 3)) +
      4*layerCount xs (fun d => decide (h d = 4))) % 8 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have hrest := ih (fun d hd => hkind d (by simp [hd])) (fun d hd => hu d (by simp [hd]))
    have hOdd := hu a (by simp)
    rcases hkind a (by simp) with h1 | h2 | h4 | h8
    · simp only [layerCount,List.map_cons,List.sum_cons,List.filter_cons,h1,
        if_true,show (1:Nat) ≠ 2 by decide,show (1:Nat) ≠ 4 by decide,false_and,
        decide_false,Bool.false_eq_true,if_false,Nat.one_mul] at *
      have heq : a = a := rfl
      omega
    · have hR : u a % 4 = 1 ∨ u a % 4 = 3 := by omega
      rcases hR with hh | hh <;> have hterm : (2*u a)%8 = 2*(u a%4) := (by omega) <;>
        simp only [layerCount,List.map_cons,List.sum_cons,List.filter_cons,h2,
          show (2:Nat) ≠ 1 by decide,show (2:Nat) ≠ 4 by decide,if_false,
          if_true,hh, true_and, decide_true, decide_false,
          show (1:Nat) ≠ 3 by decide, show (3:Nat) ≠ 1 by decide,
          Bool.false_eq_true,List.length_cons,Nat.zero_add] at * <;>
        omega
    · simp only [layerCount,List.map_cons,List.sum_cons,List.filter_cons,h4,
        show (4:Nat) ≠ 1 by decide,show (4:Nat) ≠ 2 by decide,if_false,false_and,
        if_true,decide_true,decide_false,Bool.false_eq_true,
        List.length_cons,Nat.zero_add] at *
      omega
    · have h1 : h a ≠ 1 := by omega
      have h2 : h a ≠ 2 := by omega
      have h4 : h a ≠ 4 := by omega
      have hw : h a*u a % 8=0 := by
        rw [Nat.mul_mod (h a) (u a) 8,h8,Nat.zero_mul]
      simp only [layerCount,List.map_cons,List.sum_cons,List.filter_cons,h1,h2,h4,
        false_and,decide_false,Bool.false_eq_true,if_false,Nat.zero_add] at *
      omega

/-- Connect the arithmetic carry directly to counts, retaining only
the top-layer weight check as a separate hypothesis. -/
theorem three_layer_counts_carry (P A x : Nat) (xs : List Nat) (s h u : Nat → Nat)
    (hA : A%2=1) (hP : P%8=0) (hs : ∀ d ∈ xs, 0 < s d)
    (hdata : ∀ d ∈ xs, d = s d*u d ∧ P = s d*h d ∧ u d%2=1 ∧ u d ∣ A)
    (hkind : ∀ d ∈ xs, h d = 1 ∨ h d = 2 ∨ h d = 4 ∨ h d%8 = 0)
    (htop : (xs.map (fun d => if h d = 1 then u d else 0)).sum % 8 = (4*x)%8)
    (he : numer xs = denom xs) :
    let pos := layerCount xs (fun d => decide (h d = 2 ∧ u d%4=1))
    let neg := layerCount xs (fun d => decide (h d = 2 ∧ u d%4=3))
    let C := layerCount xs (fun d => decide (h d = 4))
    ((pos:Int)-neg)%2=0 ∧ (C:Int)%2=((x:Int)+((pos:Int)-neg)/2)%2 := by
  dsimp
  apply dyadic_three_layers_of_unit_sum P A xs s h u hA hP hs hdata he
  have hh := layer_counts_supply_mod8 xs h u hkind (fun d hd => (hdata d hd).2.2.1)
  rw [hh]
  omega

private theorem top_sum_given_pair (xs : List Nat) (h u : Nat → Nat)
    (P : Nat) (hP : 0 < P) (hn : xs.Nodup)
    (hpair : P ∈ xs ↔ 3*P ∈ xs)
    (hdata : ∀ d ∈ xs, h d = 1 → (d = P ∧ u d = 1) ∨ (d = 3*P ∧ u d = 3))
    (h1 : P ∈ xs → h P = 1) (h3 : 3*P ∈ xs → h (3*P) = 1) :
    (xs.map (fun d => if h d = 1 then u d else 0)).sum =
      4*(if P ∈ xs then 1 else 0) := by
  let w := fun d => if h d=1 then u d else 0
  change (xs.map w).sum = _
  by_cases hh : P ∈ xs
  · have h3m := hpair.mp hh
    have hneq : P ≠ 3*P := by omega
    have hpk : ([P,3*P] : List Nat).Nodup := by simp [hneq]
    have hlow := weighted_domination w [P,3*P] xs hpk (by
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl <;> assumption)
    have hhigh : (xs.map w).sum ≤ ([P,3*P].map w).sum := by
      suffices (xs.map w).sum = ((xs.filter (fun d => decide (h d=1))).map w).sum by
        rw [this]
        apply weighted_domination w _ _
        · exact List.Pairwise.filter _ hn
        · intro d hm
          obtain ⟨hd,hhd⟩ := List.mem_filter.mp hm
          rcases hdata d hd (of_decide_eq_true hhd) with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
      clear hn hpair hdata h1 h3 hh h3m hpk hlow
      induction xs with
      | nil => rfl
      | cons a as ih =>
        by_cases heq : h a = 1
        · simp [heq,ih]
        · simp [w,heq] at *
          assumption
    have hu1 : u P = 1 := by
      rcases hdata P hh (h1 hh) with hd | hd
      · exact hd.2
      · exact False.elim (hneq hd.1)
    have hu3 : u (3*P) = 3 := by
      rcases hdata (3*P) h3m (h3 h3m) with hd | hd
      · exact False.elim (hneq hd.1.symm)
      · exact hd.2
    simp [w, h1 hh, h3 h3m, hu1, hu3, hh] at hlow hhigh ⊢
    omega
  · have h3m : 3*P ∉ xs := fun g => hh (hpair.mpr g)
    have hw : ∀ d ∈ xs, w d = 0 := by
      intro d hd
      by_cases heq : h d=1
      · rcases hdata d hd heq with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> contradiction
      · simp [w,heq]
    have hzero : (xs.map w).sum = 0 := by
      clear hn hpair hdata h1 h3 hh h3m
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons,List.sum_cons,hw a (by simp),Nat.zero_add]
        exact ih (by intro d hd; exact hw d (by simp [hd]))
    simp [hh,hzero]

/-- Derive the top weight from the dyadic cap, rather than assuming
the count identity. The remaining hypotheses supply the odd parts and
power-of-two ratios, not any proposed choices of denominator. -/
theorem dyadic_capped_carry (k U A : Nat) (xs : List Nat) (s h u : Nat → Nat)
    (hk : 3 ≤ k) (hU : U < 4*2^k) (hA : A%2=1)
    (hs : ∀ d ∈ xs, 0 < s d)
    (hdata : ∀ d ∈ xs, d = s d*u d ∧ 2^k = s d*h d ∧ u d%2=1 ∧ u d ∣ A)
    (hkind : ∀ d ∈ xs, h d = 1 ∨ h d = 2 ∨ h d = 4 ∨ h d%8 = 0)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (hmax : ∀ d ∈ xs, d ≤ U)
    (he : numer xs = denom xs) :
    let x : Nat := if 2^k ∈ xs then 1 else 0
    let pos := layerCount xs (fun d => decide (h d = 2 ∧ u d%4=1))
    let neg := layerCount xs (fun d => decide (h d = 2 ∧ u d%4=3))
    let C := layerCount xs (fun d => decide (h d = 4))
    ((pos:Int)-neg)%2=0 ∧ (C:Int)%2=((x:Int)+((pos:Int)-neg)/2)%2 := by
  let P := 2^k
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hP8 : P % 8 = 0 := by
    change (2^k)%8=0
    have e : k = (k-3)+3 := by omega
    rw [e,Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_mod_right _ _
  have hpair := (dyadic_first_third_together k U (by omega) (by omega) xs hg hpos he hmax).1
  have htopdata : ∀ d ∈ xs, h d = 1 → (d=P ∧ u d=1) ∨ (d=3*P ∧ u d=3) := by
    intro d hd hh
    obtain ⟨de, pe, hodd,_⟩ := hdata d hd
    change P = s d*h d at pe
    rw [hh,Nat.mul_one] at pe
    rw [← pe] at de
    have hm : P*u d < P*4 := by
      rw [← de,Nat.mul_comm P 4]
      exact Nat.lt_of_le_of_lt (hmax d hd) hU
    have hlu : u d < 4 := (Nat.lt_of_mul_lt_mul_left hm)
    have hc : u d=1 ∨ u d=3 := by omega
    rcases hc with g | g
    · left; exact ⟨by simpa [g] using de,g⟩
    · right; exact ⟨by simpa [g,Nat.mul_comm] using de,g⟩
  have one_for (d : Nat) (hd : d ∈ xs) (hodd : d=P ∨ d=3*P) : h d=1 := by
    obtain ⟨de,pe,hu,_⟩ := hdata d hd
    change P = s d*h d at pe
    have hdiv : 0 < h d := by
      by_cases hz : h d=0
      · simp [hz] at pe; omega
      · omega
    have hn : h d % 2 = 1 := by
      have e : u d = h d ∨ u d = 3*h d := by
        rcases hodd with eq | eq
        · left
          apply Nat.eq_of_mul_eq_mul_left (hs d hd)
          exact de.symm.trans (eq.trans pe)
        · right
          apply Nat.eq_of_mul_eq_mul_left (hs d hd)
          calc
            s d*u d = d := de.symm
            _ = 3*P := eq
            _ = s d*(3*h d) := by rw [pe]; ac_rfl
      rcases e with eq | eq <;> omega
    rcases hkind d hd with hh|hh|hh|hh <;> omega
  have htop := top_sum_given_pair xs h u P hP (smallGaps_nodup _ hg) hpair htopdata
      (fun g => one_for P g (Or.inl rfl)) (fun g => one_for (3*P) g (Or.inr rfl))
  exact three_layer_counts_carry P A (if P ∈ xs then 1 else 0) xs s h u hA hP8 hs hdata
    hkind (congrArg (fun x : Nat => x%8) htop) he

#print axioms dyadic_capped_carry
#print axioms top_sum_given_pair
#print axioms three_layer_counts_carry
#print axioms layer_counts_supply_mod8
end Erdos287
