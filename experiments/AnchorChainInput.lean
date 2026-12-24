module
public import AnchorGreedyFeasible
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- A gap-two sum-one list cannot contain a chain of selected
anchors whose segment minimum exceeds one. This is a reusable
certificate wrapper independent of the interval scale. -/
theorem anchor_chain_exclusion (a : Nat) (as ys : List Nat)
    (ha : 0<a) (hs : (a::as).Pairwise (· < ·))
    (hmem : ∀ d∈a::as,d∈a::ys)
    (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (he : unitSum (a::ys)=1) (hm : 1<1/(a:ℚ)+anchorChainExtra (a::as)) : False := by
  have hh := anchor_chain_mass_lower a as ys ha hs hmem hp hg
  rw [he] at hh
  exact (not_lt_of_ge hh) hm

/-- Arithmetic omission-to-anchor certificate for arbitrary n. -/
theorem interior_omission_forces_neighbors (xs : List Nat) (n : Nat)
    (hn : 0<n) (hg : smallGaps xs) (habs : n∉xs)
    (hlo : ∃ a∈xs,a<n-1) (hhi : ∃ b∈xs,n+1<b) :
    n-1∈xs ∧ n+1∈xs := by
  constructor
  · by_contra hh
    have hhi' : ∃ b∈xs,n-1+1<b := by
      obtain ⟨b,hb,hhb⟩ := hhi
      exact ⟨b,hb,by omega⟩
    exact no_internal_two_omissions xs (n-1) hg hlo hhi' hh (by rwa [show n-1+1=n by omega])
  · by_contra hh
    apply no_internal_two_omissions xs n hg _ hhi habs hh
    obtain ⟨a,ha,hha⟩ := hlo
    exact ⟨a,ha,by omega⟩

#print axioms anchor_chain_exclusion
#print axioms interior_omission_forces_neighbors
end Erdos287
