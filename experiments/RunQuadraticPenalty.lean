import PrimeRunMassMargin
open scoped BigOperators
/-- A simple exact quadratic lower bound for the triangular penalty. -/
theorem run_triangle_lower (r t : ℕ) (h : 4*t≤r) :
    t*t≤∑ j : Fin r,min j.val (r-1-j.val) := by
  classical
  let f : Fin t→Fin r := fun j=>⟨t+j.val,by have := j.isLt;omega⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    change t+i.val=t+j.val at hh
    omega
  let w : Fin r→ℕ := fun j=>min j.val (r-1-j.val)
  calc
    _ = ∑ _ : Fin t,t := by simp [Nat.mul_comm]
    _ ≤ ∑ j : Fin t,w (f j) := Finset.sum_le_sum (fun j _=>by
      have := j.isLt
      dsimp [w,f]
      omega)
    _ = ∑ j∈Finset.univ.image f,w j := by rw [Finset.sum_image (fun _ _ _ _ e=>hinj e)]
    _ ≤ ∑ j,w j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
#print axioms run_triangle_lower
