import CompactSupportedGapReach
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def fixtureW (d:ℕ):ℕ := ([36,0,216,288,27,0,24,0,108,144,216,0,18,0,216,16,324,0,360,0]:List ℕ)[d-12]!

theorem fixture_weight_agreement :
    ∀ d∈List.range' 12 20, (432*167133741775)/d ≡ 167133741775*fixtureW d [MOD 432] := by
  decide +kernel

theorem fixture_supported_reach :
    ∀ r∈supportedReach 432 fixtureW true (List.range' 13 18),
      (fixtureW 12+fixtureW 31+r)%432≠0 := by
  decide +kernel

theorem supported_fixture_no_list (S:ℕ→Bool)
    (h:gapTailOK S true (List.range' 13 18)) :
    ¬432∣fixtureW 12+fixtureW 31+(((List.range' 13 18).filter S).map fixtureW).sum := by
  intro hdiv
  obtain ⟨r,hr,hzero⟩:=supportedReachingAnchors 432 fixtureW 12 31 _ S h hdiv
  exact fixture_supported_reach r hr hzero

#print axioms fixture_weight_agreement
#print axioms supported_fixture_no_list
end Erdos287
