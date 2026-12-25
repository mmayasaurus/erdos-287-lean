import Mathlib.Tactic
open scoped BigOperators
/-! Integer deficit count complements the fractional price bound.
It is not added to the price bound, since both charge the same sites. -/
theorem rounded_deficit_count {ι P : Type*} [DecidableEq ι] [DecidableEq P]
    (B D : Finset ι) (R : Finset P) (C : P→Finset ι) (k : P→ℕ) (t : ℕ)
    (hk : ∀ p∈R,k p≤(D∩C p).card)
    (hc : ∀ i∈D\B,(R.filter fun p=>i∈C p).card≤t) :
    (∑ p∈R,(k p-(B∩C p).card))≤(D\B).card*t := by
  have hdef (p : P) (hp : p∈R) :
      k p-(B∩C p).card≤((D\B)∩C p).card := by
    have hsub : D∩C p ⊆ (B∩C p)∪((D\B)∩C p) := by
      intro i hi
      obtain ⟨hd,hc⟩ := Finset.mem_inter.mp hi
      by_cases hb : i∈B
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hb,hc⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hd,hb⟩,hc⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hk p hp
    omega
  calc
    _ ≤ ∑ p∈R,((D\B)∩C p).card := Finset.sum_le_sum hdef
    _ = ∑ p∈R,∑ i∈D\B,if i∈C p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter]
      simp
    _ = ∑ i∈D\B,∑ p∈R,if i∈C p then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _i∈D\B,t := by
      apply Finset.sum_le_sum
      intro i hi
      rw [←Finset.sum_filter]
      simpa using hc i hi
    _ = _ := by simp
theorem rounded_count_lower {ι P : Type*} [DecidableEq ι] [DecidableEq P]
    (B D : Finset ι) (R : Finset P) (C : P→Finset ι) (k : P→ℕ) (t m : ℕ)
    (hk : ∀ p∈R,k p≤(D∩C p).card)
    (hc : ∀ i∈D\B,(R.filter fun p=>i∈C p).card≤t)
    (hm : m*t < ∑ p∈R,(k p-(B∩C p).card)) :
    m < (D\B).card := by
  have h := rounded_deficit_count B D R C k t hk hc
  by_contra! hn
  have hh := Nat.mul_le_mul_right t hn
  omega
theorem rounded_cost_obstruction {ι : Type*} [DecidableEq ι]
    (B D : Finset ι) (m : ℕ) (c base : ℚ) (cost : ι→ℚ)
    (hc : 0≤c) (hcount : m≤(D\B).card)
    (hcost : ∀ i∈D\B,c≤cost i)
    (hbad : 1<base+(m:ℚ)*c) :
    1<base+∑ i∈D\B,cost i := by
  have hh : (m:ℚ)*c≤((D\B).card:ℚ)*c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hc
  have hsum : ((D\B).card:ℚ)*c≤∑ i∈D\B,cost i := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hcost
  linarith
#print axioms rounded_count_lower
#print axioms rounded_cost_obstruction
