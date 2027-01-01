import XingModRejectStronger
import XingPinnedModFixture
open scoped BigOperators
namespace Erdos287

/-- A concrete exact residue exclusion occurs even though
the same row's interval accepts a multiple of the base prime. -/
theorem xing_mod_reject_fixture :
    xingModCanReject ({5}:Finset ℕ) (Finset.Icc 5 15) 3 15 3 := by
  classical
  refine ⟨5,1,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  dsimp
  have he:((Finset.Icc 1 3).filter (fun j=>5*j∈({5}:Finset ℕ)))={1}:=by decide
  have hv:((Finset.Icc 1 3).filter (fun j=>5*j∈Finset.Icc 5 15))={1,2,3}:=by decide
  rw [he,hv]
  have hlist:(({1,2,3} \ {1}:Finset ℕ).sort (·≤·))=[2,3]:=by
    have heq:({1,2,3} \ {1}:Finset ℕ)=([2,3]:List ℕ).toFinset:=by decide
    rw [heq]
    apply List.SortedLT.sort_toFinset
    decide
  rw [hlist]
  decide +kernel

#print axioms xing_mod_reject_fixture
end Erdos287
