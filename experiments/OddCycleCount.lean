import Mathlib.Tactic
open scoped BigOperators
/-! Any cycle cover with odd length requires rounding up half the
vertices. The theorem applies whenever arithmetic or gap clauses
force the edge cover. -/
theorem odd_cycle_rounded {n : ℕ} (x : Fin n→ℕ) (f : Equiv.Perm (Fin n))
    (h : ∀ i,1≤x i+x (f i)) (k : ℕ) (hn : n=2*k+1) :
    k+1≤∑ i,x i := by
  have hs : (∑ i : Fin n,1)≤∑ i : Fin n,(x i+x (f i)) := Finset.sum_le_sum (fun i _=>h i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp f x] at hs
  simp at hs
  omega
#print axioms odd_cycle_rounded
theorem odd_cycle_weighted_floor {n : ℕ} (x : Fin n→ℕ) (w : Fin n→ℚ)
    (f : Equiv.Perm (Fin n)) (c : ℚ)
    (h : ∀ i,1≤x i+x (f i)) (k : ℕ) (hn : n=2*k+1)
    (hc : 0≤c) (hw : ∀ i,c≤w i) :
    ((k+1:ℕ):ℚ)*c≤∑ i,(x i:ℚ)*w i := by
  have hcount := odd_cycle_rounded x f h k hn
  have h1 : ((k+1:ℕ):ℚ)*c≤(∑ i,(x i:ℚ))*c := by
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast hcount
  rw [Finset.sum_mul] at h1
  exact h1.trans (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hw i) (by positivity)))
#print axioms odd_cycle_weighted_floor
