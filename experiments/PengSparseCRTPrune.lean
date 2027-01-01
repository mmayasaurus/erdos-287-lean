import PengSparseEdgeLCM
namespace Erdos287
/-- If the graph's independence capacity is small and its
actual period too short, its edge congruences cannot even be
pairwise compatible. This is a pre-sieve graph-design rejection. -/
theorem peng_sparse_period_reject (A:Finset ℕ) (E:ℕ→ℕ→Prop) [DecidableRel E]
    (H r:ℕ) (hmax:∀ a∈A,a≤H)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (hbad:r*(Nat.log 2 (((A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2)).lcm (fun e=>e.2-e.1)+H)+1)<A.card):
    ∃ i∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      ∃ j∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      ¬i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)] := by
  classical
  by_contra h
  push_neg at h
  exact (not_le_of_gt hbad) (peng_sparse_edge_period_bound A E H r hmax hsym hcap h)
#print axioms peng_sparse_period_reject
end Erdos287
