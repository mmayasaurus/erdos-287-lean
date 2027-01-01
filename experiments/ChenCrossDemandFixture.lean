import ChenExactCrossFiberCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- In the actual denominator interval 3..20, the row at prime 3
has exactly two ways to attain 1/2; the complementary row has
exactly one way to attain 4967/7280. Both separate local gap tests
and endpoint tests pass, but the cross demands rule out both.
This is a finite restricted-mass example, not the target 1. -/
def chenFixtureU:Finset ℕ:={3,6,9,12,15,18}
def chenFixtureV:Finset ℕ:={4,5,7,8,10,11,13,14,16,17,19,20}
def chenFixtureW (n:ℕ):ℚ:=1/n

theorem chen_cross_fixture_local :
    reciprocalMassFiber chenFixtureU chenFixtureW (1/2)=
      {{3,6},{3,9,18}} := by decide +kernel

theorem chen_cross_fixture_other :
    reciprocalMassFiber chenFixtureV chenFixtureW (4967/7280)=
      {{4,7,10,13,16,20}} := by decide +kernel

theorem chen_cross_fixture_excludes :
    ∀ A∈reciprocalMassFiber chenFixtureU chenFixtureW (1/2),
      ∀ B∈reciprocalMassFiber chenFixtureV chenFixtureW (4967/7280),
        rowGapSafe chenFixtureU A∧rowGapSafe chenFixtureV B∧
        3∈A∪B∧20∈A∪B∧¬crossDemand chenFixtureU chenFixtureV A⊆B := by
  rw [chen_cross_fixture_local,chen_cross_fixture_other]
  decide +kernel

#print axioms chen_cross_fixture_local
#print axioms chen_cross_fixture_other
#print axioms chen_cross_fixture_excludes
end
end Erdos287
