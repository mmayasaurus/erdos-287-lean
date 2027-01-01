import XingCenteredTaylor
open scoped BigOperators
namespace Erdos287

/-- Telescoping difference for factors in the unit disk. -/
theorem xing_product_perturbation (S:Finset ℕ) (a b:ℕ→ℂ)
    (ha:∀ j∈S,‖a j‖≤1) (hb:∀ j∈S,‖b j‖≤1):
    ‖(∏ j∈S,a j)-(∏ j∈S,b j)‖≤∑ j∈S,‖a j-b j‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have haT:∀ i∈T,‖a i‖≤1:=fun i hi=>ha i (Finset.mem_insert_of_mem hi)
    have hbT:∀ i∈T,‖b i‖≤1:=fun i hi=>hb i (Finset.mem_insert_of_mem hi)
    have hp:‖∏ i∈T,a i‖≤1:=by rw [norm_prod];exact Finset.prod_le_one₀ (fun i _=>norm_nonneg _) haT
    have hbj:‖b j‖≤1:=hb j (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Finset.sum_insert hj]
    have he:a j*(∏ i∈T,a i)-b j*(∏ i∈T,b i)=
        (a j-b j)*(∏ i∈T,a i)+b j*((∏ i∈T,a i)-(∏ i∈T,b i)):=by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h1:=mul_le_of_le_one_right (norm_nonneg (a j-b j)) hp
    have h2:=mul_le_of_le_one_left (norm_nonneg ((∏ i∈T,a i)-(∏ i∈T,b i))) hbj
    exact add_le_add h1 (h2.trans (ih haT hbT))

#print axioms xing_product_perturbation
end Erdos287
