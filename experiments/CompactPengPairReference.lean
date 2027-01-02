import CompactPengPairCutoff

namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
/-- The initial linear-sieve function at the original Peng parameter
    s=4 b_s lies in its calibrated interval [1,3]. -/
def compactPairFactor : ℝ :=
  (2*exp eulerMascheroniConstant)/(4*(10767/20000)) + 2/10^6

theorem compact_pair_factor_pos : 0<compactPairFactor := by
  unfold compactPairFactor
  positivity

theorem compact_calibrated_pair_coefficient :
    (1+1/100000:ℝ)*(4*exp (-eulerMascheroniConstant)*(1+1/1000000))*
      compactPairFactor≤2/(10767/20000)+3/10000 := by
  have hγ:exp (-eulerMascheroniConstant)≤1:=exp_le_one_iff.mpr
    (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hγ0:0≤exp (-eulerMascheroniConstant):=(exp_pos _).le
  have he:exp (-eulerMascheroniConstant)*exp eulerMascheroniConstant=1:=by
    rw [←exp_add,neg_add_cancel,exp_zero]
  unfold compactPairFactor
  norm_num
  nlinarith only [he,hγ,hγ0]

/-- The small-prime marked reference, after ordinary-prime normalization
and two-stage survival, has the original pair coefficient at reduced scale.
This is the main-term budget, not the dispersion/error estimate. -/
theorem compact_pair_reference_two_stage (n D:ℕ) (N X I:ℝ)
    (hk:10^4≤n+2) (hD:0<D) (hDb:D≤2^((n+2)^10))
    (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hX:0≤X) (hI:0≤I):
    let U:=2^(2*(n+2)^6)
    let y:=compactRhoCutoff N
    let Q:=compactLastSiftingPrime N
    (1+1/100000:ℝ)*(X*I/(compactMarkedNormalization n U D y N*log N))*
      compactPairSurvivalProduct y Q*compactPairFactor ≤
      (2/(10767/20000)+3/10000)*(X*I/compactZeroNormalization (n+2) U D N) := by
  let U:=2^(2*(n+2)^6)
  let y:=compactRhoCutoff N
  let Q:=compactLastSiftingPrime N
  let W:=preSieveModulus U D
  let Z0:=compactZeroNormalization (n+2) U D N
  let Zm:=compactMarkedNormalization n U D y N
  have hZ0:0<Z0:=(compact_zero_normalization_bounds _ _ _ _ hN).1
  have hlog:0<log N:=log_pos hN
  have hZm:0<Zm:=by
    unfold Zm compactMarkedNormalization
    have hphi:0<((preSieveModulus U D).totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (preSieveModulus_pos U D)
    have hF:0<compactFrozenReal U D:=(compact_frozen_real_bounds U D).1
    have hP:=preSievedPrimeProduct_pos y W
    change 0<((preSieveModulus U D).totient:ℝ)*(preSievedPrimeProduct y W)⁻¹*compactFrozenReal U D^n*(log N)^n
    positivity
  have hratio:=compact_normalization_ratio n U D y N hN
  change Z0/Zm=compactFrozenReal U D*(log N)^2*preSievedPrimeProduct y W at hratio
  have href:X*I/(Zm*log N)=(X*I/Z0)*(compactFrozenReal U D*log N*preSievedPrimeProduct y W):=by
    calc
      X*I/(Zm*log N) = (X*I/Z0)*(Z0/Zm)/log N := by field_simp
      _ = _ := by rw [hratio];field_simp 
  obtain ⟨hyQ,hQ,hQlog,hl⟩:=compact_pair_cutoff_conditions (n+2) N (by omega) hscale
  have hW:=compact_pair_presieve_le_rho (n+2) D N hk hD hDb hscale
  have hs:=compact_normalized_survival_bound U D y Q N hyQ hW hQ hQlog hl
  have hF:0≤compactFrozenReal U D*log N*preSievedPrimeProduct y W:=
    mul_nonneg (mul_nonneg (compact_frozen_real_bounds U D).1.le hlog.le)
      (preSievedPrimeProduct_pos y W).le
  have hs' := (mul_le_mul_of_nonneg_left (compact_pair_survival_le y Q).2 hF).trans hs
  have hp:=mul_le_mul_of_nonneg_left hs'  (by norm_num:0≤(1+1/100000:ℝ))
  have hp':=(mul_le_mul_of_nonneg_right hp compact_pair_factor_pos.le).trans compact_calibrated_pair_coefficient
  have hfinal:=mul_le_mul_of_nonneg_right hp' (div_nonneg (mul_nonneg hX hI) hZ0.le)
  change (1+1/100000:ℝ)*(X*I/(Zm*log N))*compactPairSurvivalProduct y Q*compactPairFactor≤_
  rw [href]
  convert hfinal using 1 <;> ring

#print axioms compact_calibrated_pair_coefficient
#print axioms compact_pair_reference_two_stage
end
end Erdos287.CompactPole
