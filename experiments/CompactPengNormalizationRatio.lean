import CompactPengZeroNormalization
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000
theorem compact_presieve_factors (U D:ℕ) :
    (preSieveModulus U D).primeFactors=preSievePrimes U D:=by
  unfold preSieveModulus
  exact Nat.primeFactors_prod (fun p hp=>prime_of_mem_preSievePrimes hp)
theorem compact_totient_frozen (U D:ℕ):
    ((preSieveModulus U D).totient:ℝ)=(preSieveModulus U D:ℝ)*compactFrozenReal U D:=by
  have hp:=Nat.totient_eq_mul_prod_factors (preSieveModulus U D)
  have hr:=congrArg (fun x:ℚ=>(x:ℝ)) hp
  push_cast at hr
  rw [compact_presieve_factors] at hr
  simpa [compactFrozenReal,one_div] using hr
theorem compact_normalization_ratio (n U D y:ℕ) (N:ℝ) (hN:1<N):
    compactZeroNormalization (n+2) U D N / compactMarkedNormalization n U D y N =
    compactFrozenReal U D*(Real.log N)^2*preSievedPrimeProduct y (preSieveModulus U D):=by
  have hw:0<(preSieveModulus U D:ℝ):=by exact_mod_cast preSieveModulus_pos U D
  have hf:0<compactFrozenReal U D:=(compact_frozen_real_bounds U D).1
  have hg:=preSievedPrimeProduct_pos y (preSieveModulus U D)
  have hn:=Real.log_pos hN
  unfold compactZeroNormalization compactMarkedNormalization
  rw [compact_totient_frozen,pow_add,pow_add]
  field_simp [hw.ne',hf.ne',hg.ne',hn.ne']
  <;> ring
#print axioms compact_presieve_factors
#print axioms compact_totient_frozen
#print axioms compact_normalization_ratio
end
end Erdos287.CompactPole
