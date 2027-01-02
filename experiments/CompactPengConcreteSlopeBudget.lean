import CompactPengConcreteCountError
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin
set_option maxHeartbeats 1000000

/-- A positive template whose slopes and differences divide D has all
of its exceptional primes frozen in the actual pre-sieve. -/
theorem compact_slope_conditions_of_modulus {k:ℕ} (a:Fin k→ℕ) (U D:ℕ)
    (hD:0<D) (ha:∀ i,0<a i)
    (hdiv:∀ i,a i∣D)
    (hdiff:∀ i j,i≠j→∀ p:ℕ,p.Prime→(a i:ℤ)≡a j [ZMOD p]→p∣D):
    compactSlopeConditions a (preSieveModulus U D):=by
  have hpW(p:ℕ)(hp:p.Prime)(hd:p∣D):p∣preSieveModulus U D:=by
    unfold preSieveModulus
    apply Finset.dvd_prod_of_mem
    unfold preSievePrimes
    exact Finset.mem_union_right _ ((Nat.mem_primeFactors_of_ne_zero hD.ne').mpr ⟨hp,hd⟩)
  refine ⟨ha,fun i p hp hd=>hpW p hp (hd.trans (hdiv i)),fun i j hij p hp h=>hpW p hp (hdiff i j hij p hp h)⟩

theorem compact_prime_form_endpoint_bound (k D:ℕ) (N:ℝ) (a r:ℕ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hN:1<N) (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N)
    (ha:a≤D) (hr:(r:ℝ)≤40*N):
    ((a*r+1:ℕ):ℝ)≤N^(1001/1000:ℝ):=by
  have hD1:1≤(D:ℝ):=by exact_mod_cast hD
  have hD0:0≤(D:ℝ):=by positivity
  have hA:(a:ℝ)≤D:=by exact_mod_cast ha
  have hR:0≤(r:ℝ):=by positivity
  have hN0:0<N:=by linarith
  have hB:41*(D:ℝ)≤N^(1/1000:ℝ):=(compact_peng_actual_arithmetic_scales k D N hk hD hDb hscale).2.1
  calc
    _=(a:ℝ)*r+1:=by push_cast;rfl
    _≤41*(D:ℝ)*N:=by
      have h:=mul_le_mul hA hr hR hD0
      have hh:1≤(D:ℝ)*N:=one_le_mul_of_one_le_of_one_le hD1 hN.le
      nlinarith
    _≤N^(1/1000:ℝ)*N:=mul_le_mul_of_nonneg_right hB hN0.le
    _=N^(1001/1000:ℝ):=by calc
      _=N^(1/1000:ℝ)*N^(1:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add hN0];norm_num
#print axioms compact_slope_conditions_of_modulus
#print axioms compact_prime_form_endpoint_bound
end
end Erdos287.CompactPole
