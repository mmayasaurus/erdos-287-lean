import XingRelativeGaussian
open scoped BigOperators
namespace Erdos287

/-- Product perturbations relative to 1 grow at most exponentially in
the sum of their individual errors. -/
theorem xing_prod_near_one (S:Finset ℕ) (a:ℕ→ℂ) (e:ℕ→ℝ)
    (he:∀ n∈S,0≤e n∧‖a n-1‖≤e n):
    ‖(∏ n∈S,a n)-1‖≤(∏ n∈S,(1+e n))-1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert n T hn ih =>
    have hT:∀ n∈T,0≤e n∧‖a n-1‖≤e n:=fun j hj=>he j (Finset.mem_insert_of_mem hj)
    have hp:0≤∏ j∈T,(1+e j):=Finset.prod_nonneg (fun j hj=>by have :=(hT j hj).1;linarith)
    have hne:0≤e n∧‖a n-1‖≤e n:=he n (Finset.mem_insert_self _ _)
    have ha:‖a n‖≤1+e n:=by
      have h:=norm_add_le (a n-1) 1
      rw [sub_add_cancel,norm_one] at h
      linarith
    have hP:‖∏ j∈T,a j‖≤∏ j∈T,(1+e j):=by
      have h:=norm_add_le ((∏ j∈T,a j)-1) 1
      rw [sub_add_cancel,norm_one] at h
      linarith [ih hT]
    rw [Finset.prod_insert hn,Finset.prod_insert hn]
    have hsplit:a n*(∏ j∈T,a j)-1=(a n-1)*(∏ j∈T,a j)+((∏ j∈T,a j)-1):=by ring
    rw [hsplit]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h1:=mul_le_mul hne.2 hP (norm_nonneg _) hne.1
    calc
      _≤e n*(∏ j∈T,(1+e j))+((∏ j∈T,(1+e j))-1):=add_le_add h1 (ih hT)
      _=_:=by ring

theorem xing_prod_near_one_exp (S:Finset ℕ) (a:ℕ→ℂ) (e:ℕ→ℝ)
    (he:∀ n∈S,0≤e n∧‖a n-1‖≤e n):
    ‖(∏ n∈S,a n)-1‖≤Real.exp (∑ n∈S,e n)-1 := by
  apply (xing_prod_near_one S a e he).trans
  apply sub_le_sub_right
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun n hn=>by have :=(he n hn).1;linarith) (fun n hn=>by linarith [Real.add_one_le_exp (e n)])

#print axioms xing_prod_near_one
#print axioms xing_prod_near_one_exp
end Erdos287
