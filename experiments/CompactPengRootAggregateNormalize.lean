import CompactPengRootAggregatePayment
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem compact_normalized_collision_aggregate_payment (n U D:ℕ) (N:ℝ) (q:ℕ)
    (hk:30≤n+2) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hq:Squarefree q) (hqN:(q:ℝ)≤N):
    (q.primeFactors.card:ℝ)*(n+2:ℝ)*exp (-((log N)^(1/3:ℝ))/2)*
      compactMarkedNormalization n U D (compactRhoCutoff N) N/(preSieveModulus U D).totient*(6*log N)^6≤
      1/((10:ℝ)^10*(n+2:ℝ)^(4*(n+2))):=by
  let k:=n+2
  let W:=preSieveModulus U D
  let y:=compactRhoCutoff N
  let v:=log N
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hW:0<(W.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (preSieveModulus_pos U D)
  obtain ⟨hy,hylog,hyupper,_⟩:=compact_peng_rho_cutoff k N (by dsimp [k];omega) hscale
  have hP: (preSievedPrimeProduct y W)⁻¹≤6*v:=by
    have H:=preSievedPrimeProduct_inv_le (W:=W) hy hylog
    exact H.trans (mul_le_mul_of_nonneg_left (hyupper.trans ((rpow_le_rpow_of_exponent_le hv (by norm_num: (1/3:ℝ)≤1)).trans_eq (rpow_one v))) (by norm_num))
  have hF: (compactFrozenReal U D)^n≤1:=pow_le_one₀ (compact_frozen_real_bounds U D).1.le (compact_frozen_real_bounds U D).2
  have hZ:compactMarkedNormalization n U D y N/(W.totient:ℝ)≤6*v*v^k:=by
    unfold compactMarkedNormalization
    change ((W.totient:ℝ)*(preSievedPrimeProduct y W)⁻¹*compactFrozenReal U D^n*v^n)/(W.totient:ℝ)≤_
    have H:((W.totient:ℝ)*(preSievedPrimeProduct y W)⁻¹*compactFrozenReal U D^n*v^n)/(W.totient:ℝ)=
      (preSievedPrimeProduct y W)⁻¹*compactFrozenReal U D^n*v^n:=by field_simp
    rw [H]
    calc
      _≤(6*v)*1*v^k:=mul_le_mul (mul_le_mul hP hF (pow_nonneg (compact_frozen_real_bounds U D).1.le _) (by linarith : 0≤6*v)) (pow_le_pow_right₀ hv (by dsimp [k]; omega)) (pow_nonneg (by linarith : 0≤v) _) (by linarith : 0≤6*v*1)
      _=_:=by ring
  have H:=compact_collision_aggregate_payment k N q hk hscale hq hqN
  have hmass:0≤(q.primeFactors.card:ℝ)*(n+2:ℝ)*exp (-((log N)^(1/3:ℝ))/2):=by positivity
  have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hmass) (show 0≤(6*v)^6 by positivity)
  have hK:0<(k:ℝ)^(4*k):=pow_pos (by dsimp [k]; positivity) _
  have H2:(q.primeFactors.card:ℝ)*(k:ℝ)*exp (-((log N)^(1/3:ℝ))/2)*(6*v*v^k)*(6*v)^6≤1/((10:ℝ)^10*(k:ℝ)^(4*k)):=by
    apply (le_div_iff₀ (by positivity:0<(10:ℝ)^10*(k:ℝ)^(4*k))).mpr
    have H':(q.primeFactors.card:ℝ)*(k:ℝ)*exp (-((log N)^(1/3:ℝ))/2)*(6*v*v^k)*(6*v)^6*((k:ℝ)^(4*k))≤1/10^10:=by
      convert H using 1 <;> ring
    nlinarith only [H']
  change (q.primeFactors.card:ℝ)*(n+2:ℝ)*exp (-((log N)^(1/3:ℝ))/2)*compactMarkedNormalization n U D y N/(W.totient:ℝ)*(6*v)^6≤_
  rw [mul_div_assoc]
  exact H1.trans (by simpa only [k,Nat.cast_add,Nat.cast_ofNat] using H2)
#print axioms compact_normalized_collision_aggregate_payment
end
end Erdos287.CompactPole
