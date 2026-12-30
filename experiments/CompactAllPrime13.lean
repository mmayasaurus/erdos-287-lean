import CompactDenseExplicitFive
import CompactDenseFiniteProbe
import CompactDenseCheck1
import CompactDenseCheck2
import CompactDenseCheck3
import CompactDenseCheck4
import CompactDenseCheck7
import CompactDenseTable5
import CompactDenseSix0
import CompactDenseSix1
import CompactDenseSix2
import CompactDenseSix3
import CompactDenseTable8
import CompactCofiniteTargets
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem denseTop_full_small (p:ℕ) (hp:p.Prime) (hlo:13≤p) (hhi:p<1056):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  by_cases h0:p<141
  · exact denseQuickFull p hp (denseFiniteCheck_sound 13 141 p denseCheck0 hp (by omega) (by omega))
  by_cases h1:p<269
  · exact denseQuickFull p hp (denseFiniteCheck_sound 141 269 p denseCheck1 hp (by omega) (by omega))
  by_cases h2:p<397
  · exact denseQuickFull p hp (denseFiniteCheck_sound 269 397 p denseCheck2 hp (by omega) (by omega))
  by_cases h3:p<525
  · exact denseQuickFull p hp (denseFiniteCheck_sound 397 525 p denseCheck3 hp (by omega) (by omega))
  by_cases h4:p<653
  · exact denseQuickFull p hp (denseFiniteCheck_sound 525 653 p denseCheck4 hp (by omega) (by omega))
  by_cases h5:p<781
  · exact denseTableCheck_sound 653 denseRows5 p denseTable5 hp (by omega) (by rw [denseLength5];omega)
  by_cases hs0:p<813
  · exact denseTableCheck_sound 781 denseSixRows0 p denseSixTable0 hp (by omega) (by rw [denseSixLength0];omega)
  by_cases hs1:p<845
  · exact denseTableCheck_sound 813 denseSixRows1 p denseSixTable1 hp (by omega) (by rw [denseSixLength1];omega)
  by_cases hs2:p<877
  · exact denseTableCheck_sound 845 denseSixRows2 p denseSixTable2 hp (by omega) (by rw [denseSixLength2];omega)
  by_cases hs3:p<909
  · exact denseTableCheck_sound 877 denseSixRows3 p denseSixTable3 hp (by omega) (by rw [denseSixLength3];omega)
  by_cases h7:p<1037
  · exact denseQuickFull p hp (denseFiniteCheck_sound 909 1037 p denseCheck7 hp (by omega) (by omega))
  exact denseTableCheck_sound 1037 denseRows8 p denseTable8 hp (by omega) (by rw [denseLength8];omega)

theorem denseTop_full_all (p:ℕ) (hp:p.Prime) (h13:13≤p):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  by_cases h:p<1056
  · exact denseTop_full_small p hp h13 h
  · exact denseTop_full_from1056 p hp (by omega)

theorem every_prime_from_13 (H N:ℕ):∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
    (∀ p:ℕ,p.Prime→13≤p→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
    |bandMass S-1|≤(1:ℚ)/(N+1) := by
  let F:=denseFamily 13 H le_rfl (fun p hp hpr=>denseTop_full_all p hpr hp)
  obtain ⟨B,hB,S,hS,hg,hd,hm⟩:=F.bounded_arbitrarily_near_one N
  refine ⟨B,hB,S,hS,hg,?_,hm⟩
  intro p hp hlow hhigh
  apply hd
  change p∈(Nat.primesLE H).filter (fun p=>13≤p)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hhigh,hp⟩,hlow⟩

#print axioms denseTop_full_all
#print axioms every_prime_from_13
end Erdos287.FreeLayerLift