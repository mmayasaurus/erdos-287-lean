module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

/-- The difference between choosing d rather than d+1 transfers
the first three ordinary denominator moments to degree 0,1,2
moments of the pair-choice difference. -/
theorem stripe_moment_transfer (I : Finset ℕ) (x e : ℕ→ℚ)
    (h1 : ∑ i∈I,e i*((x i+1)-x i)=0)
    (h2 : ∑ i∈I,e i*((x i+1)^2-(x i)^2)=0)
    (h3 : ∑ i∈I,e i*((x i+1)^3-(x i)^3)=0) :
    (∑ i∈I,e i)=0 ∧ (∑ i∈I,e i*x i)=0 ∧ (∑ i∈I,e i*(x i)^2)=0 := by
  have h0 : ∑ i∈I,e i=0 := by simpa using h1
  have he2 : ∀ i∈I,e i*((x i+1)^2-(x i)^2)=2*(e i*x i)+e i := by
    intro i hi; ring
  rw [sum_congr rfl he2,sum_add_distrib,←mul_sum,h0,add_zero] at h2
  have hfirst : ∑ i∈I,e i*x i=0 := by linarith
  have he3 : ∀ i∈I,e i*((x i+1)^3-(x i)^3)=3*(e i*(x i)^2)+3*(e i*x i)+e i := by
    intro i hi; ring
  rw [sum_congr rfl he3,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,h0,hfirst] at h3
  exact ⟨h0,hfirst,by linarith⟩

/-- A fixed pair stripe has N+1 allowed thresholds. Any two distinct
thresholds have unequal mass, assuming positive switch weights. -/
theorem threshold_mass_strict (N a b : ℕ) (w : ℕ→ℚ) (hab : a<b) (hb : b≤N)
    (hw : ∀ i<N,0<w i) :
    (∑ i∈Ico b N,w i)<∑ i∈Ico a N,w i := by
  have hsub : Ico b N⊆Ico a N := by
    intro i hi; exact mem_Ico.mpr ⟨hab.le.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩
  have hne : (Ico a N\Ico b N).Nonempty := by
    use a
    simp [hab,hab.trans_le hb,hab.trans_le hb]
  have hpos : 0<∑ i∈Ico a N\Ico b N,w i := sum_pos (fun i hi=>hw i (mem_Ico.mp (mem_sdiff.mp hi).1).2) hne
  have he := sum_sdiff (f:=w) hsub
  linarith

#print axioms stripe_moment_transfer
#print axioms threshold_mass_strict
end Erdos287
