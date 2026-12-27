import MixedTripleCycle
open scoped BigOperators
namespace Erdos287
/-- Mixed block labels have a phase bit: false deletes its
singleton, true restores its singleton. If no opposite-phase
singletons are adjacent, deletion-phase moves precede restoration-
phase moves; within each phase the rank order is monotone. -/
theorem mixed_phase_edge_rank {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (rank:I→ℕ) (phase:I→Bool) (M:ℕ)
    (hinj:Function.Injective rank)
    (hmax:∀ i,rank i≤M)
    (hdel:∀ t∈A\B,if phase (label t) then rank (label t)<t else rank (label t)=t)
    (hadd:∀ r∈B\A,if phase (label r) then rank (label r)=r else rank (label r)<r)
    (hsep:∀ i j, phase i=false→phase j=true→¬adjacentSites (rank i) (rank j))
    (u v:I) (hne:u≠v) (he:blockEdge A B label u v):
    (if phase v then 2*M+1-rank v else rank v)<
    (if phase u then 2*M+1-rank u else rank u):=by
  obtain ⟨t,ht,r,hr,had,htu,hrv⟩:=he
  have ht':=hdel t ht
  have hr':=hadd r hr
  rw [htu] at ht'
  rw [hrv] at hr'
  have hne':rank u≠rank v:=fun h=>hne (hinj h)
  have hu:=hmax u
  have hv:=hmax v
  cases hpu:phase u <;> cases hpv:phase v <;> simp [hpu,hpv] at ht' hr' ⊢
  · unfold adjacentSites at had
    rcases had with h|h <;> omega
  · exact False.elim (hsep u v hpu hpv (by rwa [ht',hr']))
  · omega
  · unfold adjacentSites at had
    rcases had with h|h <;> omega

/-- The same threshold argument now handles mixed orientation,
under the explicit nonadjacency condition. -/
theorem mixed_phase_threshold {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (a M:ℕ) (label:ℕ→I) (rank:I→ℕ) (phase:I→Bool)
    (J:Finset I) (t:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (hinj:Function.Injective rank) (hmax:∀ i,rank i≤M)
    (hdel:∀ n∈A\B,if phase (label n) then rank (label n)<n else rank (label n)=n)
    (hadd:∀ n∈B\A,if phase (label n) then rank (label n)=n else rank (label n)<n)
    (hsep:∀ i j,phase i=false→phase j=true→¬adjacentSites (rank i) (rank j))
    (hJ:∀ n∈((A\B)∪(B\A)),label n∈J)
    (hz:∀ i∈J,signedDelta A B (fun n=>(1:ℚ)/n) (mixedBlockSites A B label {i})=0):
    let C:=J.filter (fun i=>(if phase i then 2*M+1-rank i else rank i)≤t)
    gapSafe (mixedMask A B (mixedBlockSites A B label C)) a M∧
      gridMass (mixedMask A B (mixedBlockSites A B label C))=gridMass A:=by
  dsimp only
  let C:=J.filter (fun i=>(if phase i then 2*M+1-rank i else rank i)≤t)
  have hc:EdgeClosed (blockEdge A B label) C:=by
    intro u v hu he
    have hru: (if phase u then 2*M+1-rank u else rank u)≤t:=(Finset.mem_filter.mp hu).2
    by_cases h:u=v
    · rwa [←h]
    · have hrv:=mixed_phase_edge_rank A B label rank phase M hinj hmax hdel hadd hsep u v h he
      obtain ⟨n,hn,r,hr,_,_,hrv'⟩:=he
      exact Finset.mem_filter.mpr ⟨hrv' ▸ hJ r (Finset.mem_union_right _ hr),hrv.le.trans hru⟩
  exact mixed_closed_blocks_pass A B a M label C (fun n=>(1:ℚ)/n) (gridMass A)
    hA hB hAI hBI rfl (fun i hi=>hz i (Finset.mem_filter.mp hi).1) hc
#print axioms mixed_phase_edge_rank
#print axioms mixed_phase_threshold
end Erdos287
