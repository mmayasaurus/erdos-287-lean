import TargetLogFourierBudget
open scoped BigOperators
namespace Erdos287

/-- Large inverse rows cover every prescribed residue whenever their
divisor bound defeats all three low-energy alternatives. This is
stronger than existence of a nonempty zero subset. -/
theorem inverse_row_full_target_coverage (p:ℕ) [NeZero p]
    (J:Finset ℕ) (H R:ℕ) (hH:H≤p)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j.Coprime p)
    (hdiv:∀ n:ℕ,0<n→n≤(H+2)*p→n.divisors.card≤R)
    (hsize:2*Real.log (2*(p:ℝ))≤(J.card:ℝ))
    (hlarge:28*(R:ℝ)<J.card)
    (hcubic:128*(R:ℝ)^2*(H:ℝ)^2*Real.log (2*(p:ℝ))<(J.card:ℝ)^3) :
    ∀ r:ZMod p,∃ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)=r := by
  intro r
  by_contra! h
  have hunit:∀ j∈J,0<j ∧ j≤H ∧ (j:ZMod p)*(j:ZMod p)⁻¹=1:=fun j hj=>
    ⟨(hJ j hj).1,(hJ j hj).2.1,ZMod.coe_mul_inv_eq_one j (hJ j hj).2.2⟩
  rcases target_log_inverse_row_budget p J (fun j=>(j:ZMod p)⁻¹) H R hH hunit r h hdiv with h₁|h₁|h₁
  · exact (not_lt_of_ge hsize) h₁
  · exact (not_le_of_gt hlarge) h₁
  · exact (not_le_of_gt hcubic) h₁

/-- If the remaining free row covers all residues, any already-forced
subset can be completed, even when its own sum is nonzero. -/
theorem prescribed_row_coverage (p:ℕ) (F J:Finset ℕ) (w:ℕ→ZMod p)
    (hd:Disjoint F J)
    (hcov:∀ r:ZMod p,∃ S⊆J,(∑ c∈S,w c)=r) :
    ∃ S, F⊆S ∧ S⊆F∪J ∧ (∑ c∈S,w c)=0 := by
  obtain ⟨T,hT,hres⟩:=hcov (-(∑ c∈F,w c))
  refine ⟨F∪T,Finset.subset_union_left,Finset.union_subset_union (by rfl) hT,?_⟩
  rw [Finset.sum_union (hd.mono_right hT),hres,add_neg_cancel]
#print axioms inverse_row_full_target_coverage
#print axioms prescribed_row_coverage
end Erdos287
