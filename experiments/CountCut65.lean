module
public import CountCut65Stage8
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem cutCheck65:allCountsExcluded (countTable cutD65 40 16 40 (List.range' 25 40)) true 16 40 (cutD65-cutD65/24-cutD65/65)=true:=by
  rw [cutTEq65_25]
  decide +kernel
theorem cutExclusion65 (B:List ℕ) (ho:B.Pairwise (·<·)) (hb:∀ d∈B,24≤d∧d≤65) (hends:24∈B∧65∈B) (hg:∀ d,24≤d→d<65→d∈B∨d+1∈B) (hs:unitSum B=1):False:=by
  exact count_gap_interval_obstruction 24 65 40 cutD65 16 40 B (by decide) (by decide +kernel) ho hb hends hg (by decide) (by decide) cutCheck65 hs
#print axioms cutExclusion65
end Erdos287
