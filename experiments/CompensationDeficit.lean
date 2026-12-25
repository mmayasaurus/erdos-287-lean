import Mathlib.Tactic
open scoped BigOperators
/-! A weighted demand deficit is charged only to new sites. If the
price of all demands touching a site is at most its incremental cost,
this avoids double counting even for overlapping prime rows. -/
theorem compensation_deficit_bound {ι P : Type*} [DecidableEq ι] [DecidableEq P]
    (B D : Finset ι) (R : Finset P) (C : P→Finset ι)
    (k : P→ℕ) (price : P→ℚ) (cost : ι→ℚ)
    (hp : ∀ p∈R,0≤price p)
    (hk : ∀ p∈R,k p≤(D∩C p).card)
    (hc : ∀ i∈D\B,∑ p∈R, (if i∈C p then price p else 0)≤cost i) :
    (∑ p∈R,price p*(↑(k p-(B∩C p).card):ℚ))≤∑ i∈D\B,cost i := by
  have hdef (p : P) (hpr : p∈R) :
      k p-(B∩C p).card≤((D\B)∩C p).card := by
    have hsub : D∩C p ⊆ (B∩C p)∪((D\B)∩C p) := by
      intro i hi
      obtain ⟨hd,hc⟩ := Finset.mem_inter.mp hi
      by_cases hb : i∈B
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hb,hc⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hd,hb⟩,hc⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hk p hpr
    omega
  calc
    _ ≤ ∑ p∈R,price p*((((D\B)∩C p).card:ℕ):ℚ) := by
      apply Finset.sum_le_sum
      intro p hpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdef p hpr) (hp p hpr)
    _ = ∑ p∈R,∑ i∈D\B,if i∈C p then price p else 0 := by
      apply Finset.sum_congr rfl
      intro p hpr
      rw [←Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter]
      simp [mul_comm]
    _ = ∑ i∈D\B,∑ p∈R,if i∈C p then price p else 0 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hc
theorem compensation_mass_obstruction {ι P : Type*} [DecidableEq ι] [DecidableEq P]
    (B D : Finset ι) (R : Finset P) (C : P→Finset ι)
    (k : P→ℕ) (price : P→ℚ) (cost : ι→ℚ) (mass : ι→ℚ)
    (hp : ∀ p∈R,0≤price p)
    (hk : ∀ p∈R,k p≤(D∩C p).card)
    (hc : ∀ i∈D\B,∑ p∈R, (if i∈C p then price p else 0)≤cost i)
    (hbase : (∑ i∈B,mass i)+(∑ i∈D\B,cost i)≤∑ i∈D,mass i)
    (hbad : 1<(∑ i∈B,mass i)+∑ p∈R,price p*(↑(k p-(B∩C p).card):ℚ)) :
    (∑ i∈D,mass i)≠1 := by
  have h := compensation_deficit_bound B D R C k price cost hp hk hc
  intro he
  rw [he] at hbase
  linarith
#print axioms compensation_mass_obstruction
