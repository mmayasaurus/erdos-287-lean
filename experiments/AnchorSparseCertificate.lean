module
public import AnchorChainInput
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- A single certificate can specify only actual omitted sites.
For each desired interior anchor, a neighboring omitted site
certifies it; endpoints are supplied separately. -/
theorem anchor_exclusion_from_omissions (a M : Nat) (as F ys : List Nat)
    (ha : 0<a) (hM : M∈a::ys)
    (hs : (a::as).Pairwise (· < ·))
    (habs : ∀ d∈F,d∉a::ys)
    (hF : ∀ d∈F,a<d-1 ∧ d+1<M)
    (hcover : ∀ d∈as,d=M ∨ ∃ n∈F,d=n-1 ∨ d=n+1)
    (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (he : unitSum (a::ys)=1)
    (hm : 1<1/(a:ℚ)+anchorChainExtra (a::as)) : False := by
  apply anchor_chain_exclusion a as ys ha hs _ hp hg he hm
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · simp
  · rcases hcover d hd with rfl|⟨n,hn,hnd⟩
    · exact hM
    · obtain ⟨hlo,hhi⟩ := hF n hn
      have hboth := interior_omission_forces_neighbors (a::ys) n (by omega) hg (habs n hn) ⟨a,by simp,hlo⟩ ⟨M,hM,hhi⟩
      rcases hnd with rfl|rfl
      · exact hboth.1
      · exact hboth.2
#print axioms anchor_exclusion_from_omissions
end Erdos287
