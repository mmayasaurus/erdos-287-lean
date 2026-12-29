import MultiPoleRepairGrid
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mr_omit_all_multiples : ∀ p∈mrBad,∀ d∈mrA,¬p∣d := by
  have hp : ∀ p∈mrBad,533<p ∧ p≤800 ∧ 2*p∉lpA ∧ 2*p∉mrRestore ∧ p∉mrRestore := by decide +kernel
  intro p hpB d hd hdvd
  obtain ⟨k,hk⟩:=hdvd
  obtain ⟨hl,hu,h2a,h2r,h1r⟩:=hp p hpB
  have hdI:=Finset.mem_Icc.mp (mr_sub hd)
  have hk0:k≠0:=by intro h;subst k;simp at hk;omega
  have hkle:k≤2:=by
    by_contra! hh
    have h:=Nat.mul_le_mul (show 534≤p by omega) (show 3≤k by omega)
    omega
  have hk12:k=1∨k=2:=by omega
  rcases hk12 with rfl|rfl
  · have he:d=p:=by simpa using hk
    rcases Finset.mem_union.mp hd with h|h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (he.symm ▸ hpB))
    · exact h1r (he ▸ h)
  · have he:d=2*p:=by simpa [mul_comm] using hk
    rcases Finset.mem_union.mp hd with h|h
    · exact h2a (he ▸ (Finset.mem_sdiff.mp h).1)
    · exact h2r (he ▸ h)
theorem mr_full_grid (t:ℕ) (ht:t≤21077) :
  ∃ S⊆mrA, compactGapSafe S 350 1600 ∧
    (∀ d∈S,boundedPrimePowers d 800) ∧
    (∀ p∈mrBad,∀ d∈S,¬p∣d) ∧
    (∑ d∈S,(1:ℚ)/d)=mrMass-t*(1/3326400:ℚ) := by
  obtain ⟨S,hS,hg,_,hs⟩:=mr_exact t ht
  exact ⟨S,hS,hg,fun d hd=>mr_smooth d (hS hd),fun p hp d hd=>mr_omit_all_multiples p hp d (hS hd),hs⟩
#print axioms mr_full_grid
end Erdos287
