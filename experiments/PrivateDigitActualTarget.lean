import PrivateDigitGeometry
open scoped BigOperators
namespace Erdos287
/-- Both actual rows can be individually feasible, but fixing one
carrier to be absent makes the exact reciprocal target impossible.
This is a local row target, not a full sum-one example. -/
theorem conditioned_actual_row_target (m:Fin 256) (n:Fin 64)
    (hm:11∣digit11 m) (hn:13∣digit13 n)
    (hc:26∉digitCandidate m n)
    (ht:(∑ d∈digitSites 11 2 8 m.val,(1:ℚ)/d)+
      (∑ d∈digitSites 13 2 6 n.val,(1:ℚ)/d)=168/2520):False:=by
  have hn0:¬n.val.testBit 0:=by
    intro hbit
    apply hc
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨0,Finset.mem_filter.mpr ⟨by decide,hbit⟩,by decide⟩
  rw [←digit11_mass_transfer m hm,←digit13_mass_transfer n hn] at ht
  have he:((digit11Clear m:ℕ):ℚ)+(digit13Clear n:ℕ)=168:=by linarith
  have he' : digit11Clear m+digit13Clear n=168:=by exact_mod_cast he
  exact private_digit_fixture_exclusion m n hm hn hn0 he'
#print axioms conditioned_actual_row_target
end Erdos287

