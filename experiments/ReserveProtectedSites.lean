import ReserveFreezeBridge
open scoped BigOperators
namespace Erdos287

/-- Freezing each reserve site and its two neighbors in both
endpoint masks automatically preserves their clear status under
every mixed-mask move, including strongly connected moves. -/
theorem clear_reserve_preserved (A B C F:Finset ℕ) (a b:ℕ)
    (hA:∀ n∈C,ClearSite A a b n)
    (hB:∀ n∈C,ClearSite B a b n) :
    ∀ n∈C,ClearSite (mixedMask A B F) a b n := by
  intro n hn
  have ha:=hA n hn
  have hb:=hB n hn
  have hkeep : ∀ j,j∈A→j∈B→j∈mixedMask A B F := by
    intro j hja hjb
    unfold mixedMask
    apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨hja,?_⟩
    intro hj
    simp at hj
    tauto
  exact ⟨ha.1,ha.2.1,hkeep n ha.2.2.1 hb.2.2.1,
    hkeep (n-1) ha.2.2.2.1 hb.2.2.2.1,hkeep (n+1) ha.2.2.2.2 hb.2.2.2.2⟩
#print axioms clear_reserve_preserved
end Erdos287
