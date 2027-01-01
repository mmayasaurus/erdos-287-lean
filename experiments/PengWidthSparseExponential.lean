import PengWidthSparseCRT
namespace Erdos287
/-- Inverting the sparse width inequality. A graph with
independence capacity r cannot be packed into a width smaller
than an exponential in the vertex/independence ratio. -/
theorem peng_crt_sparse_width_exponential (A:Finset ℕ) (E:ℕ→ℕ→Prop) [DecidableRel E]
    (H r:ℕ) (hmax:∀ a∈A,a≤H) (hH:0<H) (hr:0<r)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    2^((A.card-1)/r-1)≤H := by
  have h:=peng_crt_sparse_width A E H r hmax hsym hcap hpair
  have hsub:A.card-1≤r*(Nat.log 2 H+1):=by omega
  have hdiv: (A.card-1)/r≤Nat.log 2 H+1:=by
    exact (Nat.div_le_div_right hsub).trans_eq (by rw [Nat.mul_comm,Nat.mul_div_cancel _ hr])
  have hk:(A.card-1)/r-1≤Nat.log 2 H:=by omega
  exact (Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_log_le_self 2 hH.ne')
#print axioms peng_crt_sparse_width_exponential
end Erdos287
