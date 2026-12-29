import CompactDenseTopMenu
import CompactSparseUnbounded
import CompactRatDenClear
import Mathlib.NumberTheory.PrimeCounting
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def denseFamily (X H:ℕ)
    (hX:13≤X) (hfull:∀ p≥X,∀ hp:p.Prime,∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r):DescendingTopFamily := by
  classical
  let P:Finset ℕ:=(Nat.primesLE H).filter (fun p=>X≤p)
  have hP:∀ p∈P,p.Prime ∧ X≤p:=by
    intro p hp
    obtain ⟨h,hx⟩:=Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp h).2,hx⟩
  refine ⟨P,denseTopMenu,P.sup (fun p=>(denseTopMenu p).card),fun p hp=>(hP p hp).1,
    fun p hp=>hX.trans (hP p hp).2,?_,?_⟩
  · intro p hp
    refine ⟨Finset.le_sup (f:=fun p=>(denseTopMenu p).card) hp,?_⟩
    intro k hk
    obtain ⟨he,hl,hh,hc,_,_⟩:=denseTop_props p (hX.trans (hP p hp).2) k hk
    exact ⟨he,hl,hh,hc⟩
  · intro p hp
    exact hfull p (hP p hp).2 (hP p hp).1

theorem cofinite_fixed_targets :
    ∃ X:ℕ,∀ H N:ℕ,∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,p.Prime→X≤p→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(N+1) := by
  obtain ⟨X,hX⟩:=denseTop_full_eventually
  refine ⟨X+13,?_⟩
  intro H N
  let F:=denseFamily (X+13) H (by omega) (fun p hp=>hX p (by omega))
  obtain ⟨B,hB,S,hS,hg,hd,hm⟩:=F.bounded_arbitrarily_near_one N
  refine ⟨B,hB,S,hS,hg,?_,hm⟩
  intro p hp hlow hhigh
  apply hd
  change p∈(Nat.primesLE H).filter (fun p=>X+13≤p)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hhigh,hp⟩,hlow⟩

#print axioms cofinite_fixed_targets
end Erdos287.FreeLayerLift
