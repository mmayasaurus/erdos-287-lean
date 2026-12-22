module
public import SignedSpan
@[expose] public section
namespace Erdos287
def signedExample108877 : List Int :=
  [-5040,-2520,-1680,-1260,-1008,-840,-720,-630,-560,-504,-20254,-420,
   -17138,-360,-336,-315,-6701,-280,-11726,-252,-240,-10127,18716,-210]
theorem signedExample_width : signedUpper signedExample108877 - signedLower signedExample108877 = 101837 := by decide +kernel
theorem signedExample_missing (vs : List Int) (hs : vs.Sublist signedExample108877) :
    vs.sum % 108877 ≠ 18717 := by
  have h := short_signed_span_missing 108877 (by decide) _ vs hs (by decide +kernel)
  exact h
theorem actual108877_missing :
    (requestBits 108877 5354228880 [] (List.range' 1 24)).testBit 39957 = false := by decide +kernel
#print axioms signedExample_missing
#print axioms actual108877_missing
end Erdos287
