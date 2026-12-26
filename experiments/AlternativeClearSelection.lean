import AlternativeDilationBudget
import HighMaskMinimal
open scoped BigOperators
namespace Erdos287

/-- Each alternative list may lose almost all of its sites; a
single surviving alternative per list is sufficient when the
lists describe interchangeable choices. -/
theorem common_clear_alternatives {I:Type*} [DecidableEq I]
    (W A B:Finset ℕ) (R:Finset I) (S:I→Finset ℕ) (a b:ℕ)
    (hS:∀ i∈R,∀ n∈S i,0<n)
    (hne:∀ i∈R,(S i).Nonempty)
    (hinside:∀ w∈W,∀ i∈R,∀ n∈S i,a<w*n ∧ w*n<b)
    (hW:3*((Finset.Icc a b\A)∪(Finset.Icc a b\B)).card*R.card<W.card) :
    ∃ w∈W,∀ i∈R,∃ n∈S i,ClearSite A a b (w*n) ∧ ClearSite B a b (w*n) := by
  let F:=(Finset.Icc a b\A)∪(Finset.Icc a b\B)
  obtain ⟨w,hw,hclear⟩:=alternative_dilation_protection W F R S hS hne hW
  refine ⟨w,hw,?_⟩
  intro i hi
  obtain ⟨n,hn,hcl⟩:=hclear i hi
  obtain ⟨ha,hb⟩:=hinside w hw i hi n hn
  have hA:∀ j:ℕ, a ≤ j → j ≤ b → j∉F → j∈A := by
    intro j hj hk hn
    by_contra h
    exact hn (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hk⟩,h⟩))
  have hB:∀ j:ℕ, a ≤ j → j ≤ b → j∉F → j∈B := by
    intro j hj hk hn
    by_contra h
    exact hn (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hk⟩,h⟩))
  have hh0:w*n∉F:=fun h=>(hcl _ h).1 rfl
  have hh1:w*n-1∉F:=fun h=>(hcl _ h).2.2 (by omega)
  have hh2:w*n+1∉F:=fun h=>(hcl _ h).2.1 rfl
  exact ⟨n,hn,⟨ha,hb,hA _ ha.le hb.le hh0,hA _ (by omega) (by omega) hh1,hA _ (by omega) (by omega) hh2⟩,
    ⟨ha,hb,hB _ ha.le hb.le hh0,hB _ (by omega) (by omega) hh1,hB _ (by omega) (by omega) hh2⟩⟩
#print axioms common_clear_alternatives
end Erdos287
