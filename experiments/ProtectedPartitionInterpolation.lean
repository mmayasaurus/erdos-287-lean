import PartitionPathTransfer
import ProtectedClassifiedInterpolation
open Filter
open scoped BigOperators
namespace Erdos287
theorem protected_partition_interpolation {G:Type*} [AddCommGroup G]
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
    ∃ S⊆Finset.Icc a M,A∩B⊆S ∧ gapSafe S a M ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  classical
  obtain ⟨label,hU,he⟩ := partition_block_labels A B P hP hd
  apply protected_classified_interpolation A B E a M Q label P w t z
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
#print axioms protected_partition_interpolation
end Erdos287
