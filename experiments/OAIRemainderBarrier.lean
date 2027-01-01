import OAIPredecessorCount
open scoped BigOperators
namespace Erdos287

/-- A positive remaining mass smaller than the least permitted unit
fraction cannot be repaired by adding allowed denominators. -/
theorem oai_positive_tail_barrier (S:Finset ℕ) (Z:ℕ)
    (hZ:0<Z) (hS:∀ n∈S,0<n∧n≤Z) (hne:S.Nonempty) :
    (1:ℚ)/Z≤∑ n∈S,(1:ℚ)/n := by
  obtain ⟨n,hn⟩:=hne
  have hp:=hS n hn
  have hn0:(0:ℚ)<n:=by exact_mod_cast hp.1
  have hle:(n:ℚ)≤Z:=by exact_mod_cast hp.2
  have h1:(1:ℚ)/Z≤1/n:=div_le_div_of_nonneg_left (by norm_num) hn0 hle
  exact h1.trans (Finset.single_le_sum (f:=fun i:ℕ=>(1:ℚ)/i) (fun i hi=>by positivity) hn)

/-- The unrestricted remainder identity alone cannot give a bounded
positive-denominator completion when its remaining numerator is too small. -/
theorem oai_remainder_small_tail_impossible (S:Finset ℕ) (Z M Q z h:ℕ)
    (hZ:0<Z) (hM:0<M) (hQ:0<Q) (hz:0<z) (hh:0<h)
    (hsmall:h*Z<z*M*Q)
    (hS:∀ n∈S,0<n∧n≤Z) :
    (∑ n∈S,(1:ℚ)/n)≠(h:ℚ)/(z*M*Q) := by
  intro he
  have hpos : 0<(h:ℚ)/(z*M*Q):=by positivity
  have hne:S.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at he
    linarith
  have hlt:(h:ℚ)/(z*M*Q)<1/Z:=by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    simpa using (show (h:ℚ)*Z<(z:ℚ)*M*Q by exact_mod_cast hsmall)
  have hge:=oai_positive_tail_barrier S Z hZ hS hne
  rw [he] at hge
  exact (not_lt_of_ge hge) hlt

#print axioms oai_positive_tail_barrier
#print axioms oai_remainder_small_tail_impossible
end Erdos287
