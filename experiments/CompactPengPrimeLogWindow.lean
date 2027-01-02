import CompactPengConcreteSlopeBudget
import CompactPengWeightedCountSandwich
namespace Erdos287.CompactPole
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000

/-- The log-weight removal is uniform at the reduced scale, with
the actual affine forms and interval window. -/
theorem compact_prime_log_window (k D L R a r:ℕ) (N:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hN:1<N) (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N)
    (ha:0<a) (haD:a≤D) (hNL:N≤L) (hRN:(R:ℝ)≤40*N)
    (hr:r∈Finset.Ioc L R):
    Real.log N≤Real.log (a*r+1:ℕ) ∧
      Real.log (a*r+1:ℕ)≤(1+1/100000000:ℝ)*Real.log N:=by
  have hN0:0<N:=by linarith
  have hr1:N≤(r:ℝ):=hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le)
  have hr2:(r:ℝ)≤40*N:=(by exact_mod_cast (Finset.mem_Ioc.mp hr).2: (r:ℝ)≤R).trans hRN
  have hlow:N≤(a*r+1:ℕ):=hr1.trans (by exact_mod_cast (show r≤a*r+1 by nlinarith))
  refine ⟨Real.log_le_log hN0 hlow,?_⟩
  have hAr:(a:ℝ)≤D:=by exact_mod_cast haD
  have hD1:1≤(D:ℝ):=by exact_mod_cast hD
  have hD0:0≤(D:ℝ):=by positivity
  have hhi:((a*r+1:ℕ):ℝ)≤41*(D:ℝ)*N:=by
    push_cast
    nlinarith [mul_le_mul hAr hr2 (by positivity) hD0,one_le_mul_of_one_le_of_one_le hD1 hN.le]
  have hlog:=Real.log_le_log (lt_of_lt_of_le hN0 hlow) hhi
  rw [Real.log_mul (by positivity : (41*(D:ℝ))≠0) hN0.ne'] at hlog
  have hDlog:Real.log (41*(D:ℝ))≤Real.log N/100000000:=by
    -- Apply the same full scale inequality that paid the sieve constants.
    let W:ℝ:=compactPreSieveModulus (2^(2*k^6)) D
    have hW0:0<W:=by dsimp [W];exact_mod_cast compact_preSieve_pos _ _
    have hW1:1≤W:=by dsimp [W];exact_mod_cast compact_preSieve_pos _ _
    have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
    have hC:=compact_peng_presieve_log k (D:ℝ) W (by omega) (by positivity) hW0
      (by exact_mod_cast hDb) (by dsimp [W];exact_mod_cast compact_preSieve_le (2^(2*k^6)) D hD)
    have hscale' := compact_peng_scale_from_M k (Real.log ((10:ℝ)^100*D*W*k)) 0 N (by omega) hC (by positivity) hscale
    have h51:41*(D:ℝ)≤(10:ℝ)^100*D*W*k:=by
      calc
        _≤(10:ℝ)^100*D:=mul_le_mul_of_nonneg_right (by norm_num) hD0
        _≤_:= (le_mul_of_one_le_right (by positivity) hW1).trans (le_mul_of_one_le_right (by positivity) hk1)
    have hC0:0≤Real.log ((10:ℝ)^100*D*W*k):=Real.log_nonneg (by nlinarith [h51])
    have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
    have hv:1≤Real.log N:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
    have hh:Real.log (41*(D:ℝ))≤(Real.log N)^(1/1000:ℝ):=by
      calc
        _≤Real.log ((10:ℝ)^100*D*W*k):=Real.log_le_log (by positivity) h51
        _≤Real.log ((10:ℝ)^100*D*W*k)+0+Real.log (2+Real.log N):=by
          have hp:=Real.log_nonneg (show 1≤2+Real.log N by linarith only [hv]);linarith
        _≤(2:ℝ)^(k^8+4)*(Real.log ((10:ℝ)^100*D*W*k)+0+Real.log (2+Real.log N)):=by
          apply le_mul_of_one_le_left
          · have hp:=Real.log_nonneg (show 1≤2+Real.log N by linarith only [hv]);linarith
          · exact one_le_pow₀ (by norm_num)
        _≤_:=hscale'
    have hroot:100000000≤(Real.log N)^(999/1000:ℝ):=by
      have ht:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤2^1000) hvbig (by norm_num:0≤(999/1000:ℝ))
      rw [←Real.rpow_natCast (2:ℝ) 1000,←Real.rpow_mul (by norm_num:0≤(2:ℝ))] at ht
      norm_num only [Nat.cast_ofNat] at ht
      have ht':(2:ℝ)^999≤(Real.log N)^(999/1000:ℝ):=by norm_num at ht ⊢;exact ht
      exact (by norm_num:(100000000:ℝ)≤2^999).trans ht'
    have hm:=mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg (by linarith only [hv]:0≤Real.log N) (1/1000:ℝ))
    rw [←Real.rpow_add (by linarith only [hv]:0<Real.log N),show (999/1000:ℝ)+1/1000=1 by norm_num,Real.rpow_one] at hm
    linarith only [hm,hh]
  linarith
#print axioms compact_prime_log_window
end Erdos287.CompactPole
