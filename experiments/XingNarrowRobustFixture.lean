import XingNarrowExplicitPrecision
namespace Erdos287
/-- For three-term sets chosen from eleven nearby sites, an error
at most 1/(2*10^24) forces the same selected offsets. -/
theorem xing_narrow_three_robust_fixture (S T:Finset ℤ)
    (hS:∀ x∈S,0≤x∧x≤10) (hT:∀ x∈T,0≤x∧x≤10)
    (hSc:S.card≤3) (hTc:T.card≤3)
    (he:|(∑ x∈S,(1:ℚ)/(1000000+x))-(∑ x∈T,(1:ℚ)/(1000000+x))|≤1/(2*(1000000:ℚ)^4)):
    S=T :=
  xing_narrow_explicit_precision S T 1000000 10 3 (by decide) (by decide)
    hS hT hSc hTc (by decide) he
#print axioms xing_narrow_three_robust_fixture
end Erdos287
