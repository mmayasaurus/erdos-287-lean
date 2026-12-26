import ActualInterpolationTolerance
open scoped BigOperators
namespace Erdos287

/-- A disjoint cover by concrete blocks induces the labels needed by
the gap-safe interpolation theorem. No ordering of blocks is needed. -/
theorem partition_block_labels (A B:Finset ℕ) (P:Finset (Finset ℕ))
    (hP:P.biUnion id=(A\B)∪(B\A))
    (hd:(↑P:Set (Finset ℕ)).PairwiseDisjoint id) :
    ∃ label:ℕ→Finset ℕ,
      (∀ n∈(A\B)∪(B\A),label n∈P) ∧
      ∀ i∈P,mixedBlockSites A B label {i}=i := by
  classical
  have hex : ∀ n∈(A\B)∪(B\A),∃ i∈P,n∈i := by
    intro n hn
    rw [←hP] at hn
    exact Finset.mem_biUnion.mp hn
  let label : ℕ→Finset ℕ := fun n=>if h:n∈(A\B)∪(B\A) then Classical.choose (hex n h) else ∅
  have hchoose : ∀ n∈(A\B)∪(B\A),label n∈P ∧ n∈label n := by
    intro n hn
    dsimp only [label]
    rw [dif_pos hn]
    exact Classical.choose_spec (hex n hn)
  refine ⟨label,fun n hn=>(hchoose n hn).1,?_⟩
  intro i hi
  ext n
  simp only [mixedBlockSites,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hn,he⟩
    exact he ▸ (hchoose n hn).2
  · intro hn
    have hmem : n∈(A\B)∪(B\A) := by
      rw [←hP]
      exact Finset.mem_biUnion.mpr ⟨i,hi,hn⟩
    refine ⟨hmem,?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hd (hchoose n hmem).1 hi hne) (hchoose n hmem).2 hn

/-- Real partitions (not preassigned labels) can therefore be used
directly to obtain small-error reciprocal-mass interpolation. -/
theorem partition_passing_interpolation {G:Type*} [AddCommGroup G]
    (A B E:Finset ℕ) (a M Q:ℕ) (P:Finset (Finset ℕ)) (w:ℕ→G) (t:G) (z:ℚ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (ha:0<a) (hQ:0<Q)
    (hP:P.biUnion id=(A\B)∪(B\A))
    (hd:(↑P:Set (Finset ℕ)).PairwiseDisjoint id)
    (hbase:∑ n∈A,w n=t)
    (hz:∀ i∈P,signedDelta A B w i=0)
    (hE:Q*E.card≤4*M)
    (hmix:∀ i∈P,(∃ n∈A\B,n∈i)→(∃ n∈B\A,n∈i)→i⊆E)
    (hclass:∀ i∈P,i⊆E ∨ ∃ s:ℕ,i.card≤s+1 ∧ Q*s≤M)
    (hlo:∑ n∈A,(1:ℚ)/n≤z) (hhi:z≤∑ n∈B,(1:ℚ)/n) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  classical
  obtain ⟨label,hU,he⟩ := partition_block_labels A B P hP hd
  apply classified_passing_interpolation A B E a M Q label P w t z
    hA hB hAI hBI ha hQ hU hbase _ hE _ _ hlo hhi
  · intro i hi
    rw [he i hi]
    exact hz i hi
  · intro i ⟨n,hn,hni⟩ ⟨m,hm,hmi⟩
    have hi := hU n (Finset.mem_union_left _ hn)
    rw [hni] at hi
    rw [he i hi]
    apply hmix i hi
    · exact ⟨n,hn,by rw [←he i hi]; simp [mixedBlockSites,hn,hni]⟩
    · exact ⟨m,hm,by rw [←he i hi]; simp [mixedBlockSites,hm,hmi]⟩
  · intro i hi
    rw [he i hi]
    exact hclass i hi
#print axioms partition_block_labels
#print axioms partition_passing_interpolation
end Erdos287
