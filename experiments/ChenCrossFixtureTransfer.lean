import ChenCrossDemandFixture
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The local exact counts imply a complete zero count for the
original denominator geometry at the prescribed two masses. -/
theorem chen_cross_fixture_no_list (A B:Finset ℕ)
    (hA:A∈reciprocalMassFiber chenFixtureU chenFixtureW (1/2))
    (hB:B∈reciprocalMassFiber chenFixtureV chenFixtureW (4967/7280)):
    ¬gapSafe (A∪B) 3 20 := by
  intro hgap
  have hAU:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hBV:=Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  have hdis:Disjoint chenFixtureU chenFixtureV:=by decide
  have hc:chenFixtureU∪chenFixtureV=Finset.Icc 3 20:=by decide
  have h:=(row_gap_cross_demand_exact chenFixtureU chenFixtureV A B 3 20 hdis hc hAU hBV).mp hgap
  exact (chen_cross_fixture_excludes A hA B hB).2.2.2.2 h.2.2.2.2
#print axioms chen_cross_fixture_no_list
end
end Erdos287
