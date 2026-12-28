import MediumRowZeroFree
open scoped BigOperators
namespace Erdos287
/-- Restoring omitted columns with zero inverse sum also restores
zero weight when the cleared weights are a common scalar multiple.
The scalar need not be invertible for this implication. -/
theorem maximal_prime_columns_zero_free {R:Type*} [DecidableEq R]
    (Q:ℕ) (J:Finset ℕ) (u:ZMod Q) (w:R→ℕ→ZMod Q) (t:R→ZMod Q)
    (row:ℕ→R) (r:R) (f:ℕ→ℕ) (U S:Finset ℕ) (geom:Finset ℕ→Prop)
    (hS:S⊆U) (hg:geom S)
    (hmono:∀ A B:Finset ℕ,A⊆B→B⊆U→geom A→geom B)
    (hrows:∀ r,∑ d∈S,w r d=t r)
    (hmax:∀ A⊆U,geom A→(∀ r,∑ d∈A,w r d=t r)→A.card≤S.card)
    (hsupport:∀ r d,row d ≠ r→ w r d=0)
    (hf:Set.InjOn f J)
    (hJ:∀ q∈J,f q∈U\S∧row (f q)=r)
    (hw:∀ q∈J,w r (f q)=u*(q:ZMod Q)⁻¹):
    ∀ X⊆J,X.Nonempty → ∑ q∈X,(q:ZMod Q)⁻¹ ≠ 0 := by
  classical
  intro X hX hne he
  let H:=X.image f
  have hHU:H⊆U\S:=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    exact (hJ q (hX hq)).1
  have hHrow:∀ x∈H,row x=r:=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    exact (hJ q (hX hq)).2
  have hnz:=maximal_mask_row_zero_free row w t hsupport hS hg hmono hrows hmax hHU (hne.image f) r hHrow
  apply hnz
  calc
    _=∑ q∈X,w r (f q):=Finset.sum_image (hf.mono hX)
    _=∑ q∈X,u*(q:ZMod Q)⁻¹:=Finset.sum_congr rfl (fun q hq=>hw q (hX hq))
    _=u*(∑ q∈X,(q:ZMod Q)⁻¹):=by rw [Finset.mul_sum]
    _=0:=by rw [he,mul_zero]
#print axioms maximal_prime_columns_zero_free
end Erdos287
