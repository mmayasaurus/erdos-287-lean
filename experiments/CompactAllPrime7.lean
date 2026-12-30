import CompactLowerSmallMenus
import CompactLowerUnconditional
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
noncomputable def lowerSevenFamily (H:ℕ):LowerMenuFamily := by
  classical
  let F:=denseFamily 13 H le_rfl (fun p hp hpr=>denseTop_full_all p hpr hp)
  let P:Finset ℕ:=(Nat.primesLE H).filter (fun p=>7≤p)
  let K:=fun p r=>if 13≤p then F.bandK p r else smallBandK p r
  have hP:∀ p∈P,p.Prime ∧ 7≤p ∧ p≤H:=by
    intro p hp
    obtain ⟨h,hx⟩:=Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp h).2,hx,(Nat.mem_primesLE.mp h).1⟩
  have hF:∀ p∈P,13≤p→p∈F.primes:=by
    intro p hp h13
    change p∈(Nat.primesLE H).filter (fun p=>13≤p)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hP p hp).2.2,(hP p hp).1⟩,h13⟩
  have hs:∀ p∈P,¬13≤p→p=7∨p=11:=by
    intro p hp h13
    have hh:=hP p hp
    interval_cases p <;> norm_num at *
  refine ⟨P,max 4 F.cap,fun p hp=>(hP p hp).1,fun p hp=>(hP p hp).2.1,K,?_,?_⟩
  · intro p r hp hr
    by_cases h13:13≤p
    · dsimp [K];rw [if_pos h13]
      have hh:=F.bandK_props p r (hF p hp h13) hr
      refine ⟨hh.1.trans (le_max_right _ _),?_⟩
      intro k hk
      obtain ⟨he,hl,hu,hc⟩:=hh.2 k hk
      exact ⟨he,hl,by omega,hc⟩
    · dsimp [K];rw [if_neg h13]
      have hh:=smallBandK_props p r (hs p hp h13) hr
      exact ⟨hh.1.trans (le_max_left _ _),hh.2⟩
  · intro p r hp hr x
    dsimp [K]
    split_ifs with h13
    · exact F.bandK_cover p r (hF p hp h13) hr x
    · exact smallBandK_cover p r (hs p hp h13) hr x

theorem every_prime_from_7 (H N:ℕ):∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
    (∀ p:ℕ,p.Prime→7≤p→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
    |bandMass S-1|≤(1:ℚ)/(N+1) := by
  let F:=lowerSevenFamily H
  obtain ⟨B,hB,S,hS,hg,hd,hm⟩:=F.bounded_arbitrarily_near_one N
  refine ⟨B,hB,S,hS,hg,?_,hm⟩
  intro p hp hlow hhigh
  apply hd
  change p∈(Nat.primesLE H).filter (fun p=>7≤p)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hhigh,hp⟩,hlow⟩
#print axioms every_prime_from_7
end Erdos287.FreeLayerLift
