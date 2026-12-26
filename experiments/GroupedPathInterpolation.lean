import DisjointRowPartition
open scoped BigOperators
namespace Erdos287

/-- Assemble locally certified partitions and pass to one globally
neutral gap-safe path in the product of all arithmetic tests.
A row for inactive sites may be included with trivial weights. -/
theorem grouped_path_interpolation {I:Type*} [DecidableEq I]
    (G:I→Type*) [∀ i,AddCommGroup (G i)]
    (A B E:Finset ℕ) (a M Q:ℕ)
    (R:Finset I) (C:I→Finset ℕ) (P:I→Finset (Finset ℕ))
    (w:ℕ→∀ i,G i) (t:∀ i,G i) (z:ℚ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (ha:0<a) (hQ:0<Q)
    (hcover:R.biUnion C=(A\B)∪(B\A))
    (hd:(↑R:Set I).PairwiseDisjoint C)
    (hc:∀ i∈R,(P i).biUnion id=C i)
    (hp:∀ i∈R,(↑(P i):Set (Finset ℕ)).PairwiseDisjoint id)
    (hbase:∑ n∈A,w n=t)
    (hoff:∀ i∈R,∀ n∈C i,∀ j≠i,w n j=0)
    (hz:∀ i∈R,∀ H∈P i,signedDelta A B (fun n=>w n i) H=0)
    (hE:Q*E.card≤4*M)
    (hmix:∀ i∈R,∀ H∈P i,(∃ n∈A\B,n∈H)→(∃ n∈B\A,n∈H)→H⊆E)
    (hclass:∀ i∈R,∀ H∈P i,H⊆E ∨ ∃ s:ℕ,H.card≤s+1 ∧ Q*s≤M)
    (hlo:∑ n∈A,(1:ℚ)/n≤z) (hhi:z≤∑ n∈B,(1:ℚ)/n) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧ (∑ n∈S,w n)=t ∧
      |(∑ n∈S,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  classical
  obtain ⟨he,hpd⟩ := disjoint_row_partition R C P hd hc hp
  apply partition_passing_interpolation A B E a M Q (R.biUnion P) w t z
    hA hB hAI hBI ha hQ (he.trans hcover) hpd hbase _ hE _ _ hlo hhi
  · intro H hH
    obtain ⟨i,hi,hHi⟩ := Finset.mem_biUnion.mp hH
    apply local_signed_delta_product G A B H (C i) w i _ (hoff i hi) (hz i hi H hHi)
    intro n hn
    rw [←hc i hi]
    exact Finset.mem_biUnion.mpr ⟨H,hHi,hn⟩
  · intro H hH
    obtain ⟨i,hi,hHi⟩ := Finset.mem_biUnion.mp hH
    exact hmix i hi H hHi
  · intro H hH
    obtain ⟨i,hi,hHi⟩ := Finset.mem_biUnion.mp hH
    exact hclass i hi H hHi
#print axioms grouped_path_interpolation
end Erdos287
