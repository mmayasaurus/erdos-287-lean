import ContactMenuDominance
open scoped BigOperators
namespace Erdos287

def maximalContactMenu (F:Finset (Finset ℕ)):Finset (Finset ℕ):=
  F.filter (fun S=>∀ W∈F,S⊆W→W=S)

/-- The surviving signatures form an inclusion antichain. -/
theorem maximal_contact_menu_antichain (F:Finset (Finset ℕ)) :
    ∀ U∈maximalContactMenu F,∀ V∈maximalContactMenu F,U⊆V→U=V := by
  classical
  intro U hU V hV hsub
  exact ((Finset.mem_filter.mp hU).2 V (Finset.mem_filter.mp hV).1 hsub).symm

/-- At least one maximal signature extends every passing signature. -/
theorem maximal_contact_menu_preserves (F:Finset (Finset ℕ)) :
    ∀ U∈F,∃ V∈maximalContactMenu F,U⊆V := by
  classical
  intro U hU
  obtain ⟨V,hV,hsub,hmax⟩:=maximal_menu_extension F U hU
  exact ⟨V,Finset.mem_filter.mpr ⟨hV,hmax⟩,hsub⟩
#print axioms maximal_contact_menu_antichain
#print axioms maximal_contact_menu_preserves
end Erdos287
