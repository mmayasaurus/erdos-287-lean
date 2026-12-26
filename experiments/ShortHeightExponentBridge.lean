import ShortPrimeHeightSum
open scoped BigOperators
namespace Erdos287
/-- A short row cannot lie in dyadic bands substantially below
    the largest endpoint's exponent. This is an integer-only
    transfer from the height cutoff to an exponent range. -/
theorem short_row_exponent_lower (M p H k B L:ℕ)
    (hp:0<p) (hH:M/p<H) (hB:2^B≤M)
    (hpow:H≤2^k) (hL:L+k≤B) :
    L≤Nat.log 2 p := by
  have hm : M<p*H := by
    exact (Nat.div_lt_iff_lt_mul hp).mp hH |>.trans_eq (Nat.mul_comm H p)
  have hpp : 2^B<p*2^k := hB.trans_lt (hm.trans_le (Nat.mul_le_mul_left _ hpow))
  have hh : 2^(L+k)≤2^B := Nat.pow_le_pow_right (by decide) hL
  rw [pow_add] at hh
  have h : 2^L≤p := by
    by_contra! hn
    have h' := Nat.mul_le_mul_right (2^k) hn.le
    omega
  exact Nat.le_log_of_pow_le (by decide) h

/-- The prime-count estimate of the previous module applies
    automatically to sufficiently large lower dyadic exponent. -/
theorem eventually_short_prime_height_bound :
    ∃ L0:ℕ,∀ P:Finset ℕ,∀ M L B:ℕ,L0≤L→
      (∀ p∈P,p.Prime ∧ L≤Nat.log 2 p ∧ Nat.log 2 p≤B)→
      ∑ p∈P,((M/p:ℕ):ℝ)≤((B+1-L:ℕ):ℝ)*12*M/(L+1:ℝ) := by
  obtain ⟨L0,hL0⟩ := Filter.eventually_atTop.mp eventually_dyadic_prime_count
  refine ⟨L0,?_⟩
  intro P M L B hL hP
  exact short_prime_height_sum P M L B hP
    (fun b hb=>hL0 b (hL.trans (Finset.mem_Icc.mp hb).1))
#print axioms short_row_exponent_lower
#print axioms eventually_short_prime_height_bound
end Erdos287
