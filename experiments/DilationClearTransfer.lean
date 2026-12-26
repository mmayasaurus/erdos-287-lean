import DilationProtection
import HighMaskMinimal
open scoped BigOperators
namespace Erdos287

/-- The deterministic protection budget guarantees a whole pattern
of clear selected sites in both masks, as long as all possible
dilates lie strictly inside the endpoint interval. -/
theorem common_clear_dilation (W S A B:Finset ℕ) (a b:ℕ)
    (hS:∀ n∈S,0<n)
    (hinside:∀ w∈W,∀ n∈S,a<w*n ∧ w*n<b)
    (hW:3*((Finset.Icc a b\A)∪(Finset.Icc a b\B)).card*S.card<W.card) :
    ∃ w∈W,∀ n∈S,ClearSite A a b (w*n) ∧ ClearSite B a b (w*n) := by
  let F:=(Finset.Icc a b\A)∪(Finset.Icc a b\B)
  obtain ⟨w,hw,hclear⟩ := dilation_protection W F S hS hW
  refine ⟨w,hw,?_⟩
  intro n hn
  obtain ⟨ha,hb⟩:=hinside w hw n hn
  have hA:∀ i:ℕ, a ≤ i → i ≤ b → i ∉ F → i ∈ A := by
    intro i hi hj hnot
    by_contra h
    exact hnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hj⟩,h⟩))
  have hB:∀ i:ℕ, a ≤ i → i ≤ b → i ∉ F → i ∈ B := by
    intro i hi hj hnot
    by_contra h
    exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hj⟩,h⟩))
  have hh0:w*n∉F:=fun h=>(hclear _ h n hn).1 rfl
  have hh1:w*n-1∉F:=fun h=>(hclear _ h n hn).2.2 (by omega)
  have hh2:w*n+1∉F:=fun h=>(hclear _ h n hn).2.1 rfl
  exact ⟨⟨ha,hb,hA _ ha.le hb.le hh0,hA _ (by omega) (by omega) hh1,hA _ (by omega) (by omega) hh2⟩,
    ⟨ha,hb,hB _ ha.le hb.le hh0,hB _ (by omega) (by omega) hh1,hB _ (by omega) (by omega) hh2⟩⟩
#print axioms common_clear_dilation
end Erdos287
