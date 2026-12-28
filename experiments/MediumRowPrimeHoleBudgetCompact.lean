import MediumRowZeroFree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- A full prime-column pool cannot be wholly omitted in a maximum
passing high mask. More generally, if the mask omits enough
of a column pool for the Fourier criterion, a nonempty zero-sum
subset can be restored without affecting any passing row. -/
theorem maximal_prime_column_omissions_bound_compact {R:Type*} [DecidableEq R]
    (Q W T:ℕ) [NeZero Q] (J:Finset ℕ)
    (w:R→ℕ→ZMod Q) (t:R→ZMod Q) (row:ℕ→R) (r:R)
    (f:ℕ→ℕ) (U S:Finset ℕ) (geom:Finset ℕ→Prop)
    (hS:S⊆U) (hg:geom S)
    (hmono:∀ A B:Finset ℕ,A⊆B→B⊆U→geom A→geom B)
    (hrows:∀ r,∑ d∈S,w r d=t r)
    (hmax:∀ A⊆U,geom A→(∀ r,∑ d∈A,w r d=t r)→A.card≤S.card)
    (hsupport:∀ r d,row d ≠ r→ w r d=0)
    (hf:Set.InjOn f J)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime Q∧f q∈U\S∧row (f q)=r)
    (hw:∀ q∈J,w r (f q)=(q:ZMod Q)⁻¹)
    (hW:1<W) (hQ:2*W≤Q)
    (hT:Real.log ((2*W+2)*Q:ℕ)<((T:ℝ)+1)*Real.log W)
    (hFourier:∀ E⊆J,∀ z:ZMod Q,(∀ X⊆E,∑ q∈X,(q:ZMod Q)⁻¹ ≠ z)→
      (E.card:ℝ)<2*Real.log (2*(Q:ℝ)) ∨
      (E.card:ℝ)≤28*T ∨
      (E.card:ℝ)^3≤128*(T:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(Q:ℝ)))
    (d:ℕ) (hd:d∈J):
    ((J.erase d).card:ℝ)<2*Real.log (2*(Q:ℝ)) ∨
      ((J.erase d).card:ℝ)≤28*T ∨
      ((J.erase d).card:ℝ)^3≤128*(T:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(Q:ℝ)) := by
  classical
  let E:=J.erase d
  have hmiss:∀ X⊆E,∑ q∈X,(q:ZMod Q)⁻¹ ≠ -(d:ZMod Q)⁻¹:=by
    intro X hX he
    let H:=J.image f
    have hHU:H⊆U\S:=by
      intro x hx
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
      exact (hJ q hq).2.2.2.2.1
    have hHrow:∀ x∈H,row x=r:=by
      intro x hx
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
      exact (hJ q hq).2.2.2.2.2
    have hfd:f d∈H:=Finset.mem_image.mpr ⟨d,hd,rfl⟩
    have hXE:X.image f⊆H.erase (f d):=by
      intro x hx
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hne,hqJ⟩:=Finset.mem_erase.mp (hX hq)
      exact Finset.mem_erase.mpr ⟨fun h=>hne (hf hqJ hd h),Finset.mem_image.mpr ⟨q,hqJ,rfl⟩⟩
    have hnz:=maximal_omission_missing_target row w t hsupport hS hg hmono hrows hmax r H hHU hHrow (f d) hfd (X.image f) hXE
    apply hnz
    rw [Finset.sum_image (hf.mono (hX.trans (Finset.erase_subset _ _))),hw d hd]
    rw [←he]
    apply Finset.sum_congr rfl
    intro q hq
    exact hw q ((Finset.mem_erase.mp (hX hq)).2)
  exact hFourier E (Finset.erase_subset _ _) (-(d:ZMod Q)⁻¹) hmiss

#print axioms maximal_prime_column_omissions_bound_compact
end Erdos287
