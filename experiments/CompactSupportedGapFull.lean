import CompactSupportedGapFixture
import CompactSupportedMassTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Complete reciprocal-mass exclusion for every endpoint-fixed mask
of the interval, rather than just the modular model. -/
theorem supported_gap_full (S:ℕ→Bool)
    (h:gapTailOK S true (List.range' 13 18)):
    unitSum (12::((List.range' 13 18).filter S)++[31])≠1 := by
  intro hs
  let A:=12::((List.range' 13 18).filter S)++[31]
  have hem:∀ d∈A,d∈List.range' 12 20:=by
    intro d hd
    simp only [A,List.mem_cons,List.mem_append,List.mem_singleton] at hd
    rcases hd with (rfl|hd)|hd
    · decide
    · have hh: d∈List.range' 13 18:=(List.mem_filter.mp hd).1
      rw [List.mem_range'_1] at hh ⊢
      omega
    · have he : d=31 := by simpa using hd
      subst d
      decide
  have hp:∀ d∈List.range' 12 20,0<d∧d∣432*167133741775:=by decide +kernel
  have hc: (432:ℕ).Coprime 167133741775:=by decide +kernel
  have hd:=supported_sumone_dvd 432 167133741775 fixtureW A hc
    (fun d hd=>(hp d (hem d hd)).1)
    (fun d hd=>(hp d (hem d hd)).2)
    (fun d hd=>fixture_weight_agreement d (hem d hd)) hs
  apply supported_fixture_no_list S h
  simpa [A,List.map_append,List.sum_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hd

#print axioms supported_gap_full
end Erdos287
