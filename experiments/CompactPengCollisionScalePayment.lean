import CompactPengCollisionActualMass
import CompactPengRootDecay
namespace Erdos287.CompactPole
noncomputable section
open Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-- The absolute product over compatible decorations grows only as a
fixed logarithmic power. Every colliding prime exceeds rho, so its
reciprocal pays that cost with room to spare at the reduced scale.
This is a main-density error payment, not a dispersion estimate. -/
theorem compact_collision_scale_payment (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    (6*log N)^(3*k)*3*(k:ℝ)/(compactRhoCutoff N:ℝ)≤
      exp (-((log N)^(1/3:ℝ))/2):=by
  let v:=log N
  let H:=v^(1/3:ℝ)
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv0:0<v:=lt_of_lt_of_le (by positivity) hvbig
  have hv1:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hH0:0<H:=by dsimp [H];positivity
  have hy:2≤compactRhoCutoff N:=(compact_peng_rho_cutoff k N hk hscale).1
  have hy0:0<(compactRhoCutoff N:ℝ):=by exact_mod_cast (show 0<compactRhoCutoff N by omega)
  have hfloor:exp H≤2*(compactRhoCutoff N:ℝ):=by
    unfold compactRhoCutoff
    change exp H≤2*(⌊exp H⌋₊:ℝ)
    have hg:=Nat.lt_floor_add_one (exp H)
    have hy':(1:ℝ)≤⌊exp H⌋₊:=by exact_mod_cast (show 1≤compactRhoCutoff N by omega)
    linarith
  have hP:0<(6*v)^(3*k)*6*(k:ℝ):=by positivity
  have hPlog:log ((6*v)^(3*k)*6*(k:ℝ))≤v^(1/1000:ℝ):=by
    let A:ℝ:=(6:ℝ)^(3*k+1)*k
    have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have hA:1≤A:=by unfold A;exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast (show 1≤k by omega))
    have hlog6:log 6≤6:=Real.log_le_self (by norm_num)
    have hlogA:log A≤(2:ℝ)^(3*k^6):=by
      unfold A
      rw [Real.log_mul (by positivity) hk0.ne',Real.log_pow]
      have hk6:k≤k^6:=Nat.le_self_pow (by decide) k
      have hL:((3*k+1:ℕ):ℝ)*log 6+log (k:ℝ)≤25*(k:ℝ):=by
        push_cast
        have hl:=Real.log_le_self hk0.le
        nlinarith only [hlog6,hl,hk0,mul_nonneg (show 0≤(k:ℝ) by positivity) (show 0≤6-log 6 by linarith),show (1:ℝ)≤k by exact_mod_cast (show 1≤k by omega)]
      refine hL.trans ?_
      have hpow:25*k≤2^(3*k^6):=by
        calc
          _≤32*2^k:=Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
          _=2^(5+k):=by rw [pow_add];norm_num
          _≤_:=Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hpow
    have hscale' := compact_peng_scale_from_M k (log A) 0 N (by omega) hlogA (by positivity) hscale
    have hcoef: (3*k:ℝ)≤(2:ℝ)^(k^8+4):=by
      have Hn:3*k≤2^(k^8+4):=by
        calc
          _≤4*2^k:=Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
          _=2^(2+k):=by rw [pow_add];norm_num
          _≤_:=Nat.pow_le_pow_right (by norm_num) (by have :=Nat.le_self_pow (by decide:8≠0) k;omega)
      exact_mod_cast Hn
    have hlogv:log v≤log (2+v):=Real.log_le_log hv0 (by linarith)
    have hlogv0:0≤log v:=Real.log_nonneg hv1
    have hlogA0:0≤log A:=Real.log_nonneg hA
    have hlog : log ((6*v)^(3*k)*6*(k:ℝ))=log A+((3*k:ℕ):ℝ)*log v:=by
      have he:(6*v)^(3*k)*6*(k:ℝ)=A*v^(3*k):=by unfold A;rw [mul_pow,pow_succ];ring
      rw [he,Real.log_mul (by linarith: A≠0) (by positivity),Real.log_pow]
    rw [hlog]
    calc
      _≤(2:ℝ)^(k^8+4)*(log A+0+log (2+v)):=by
        have hC1:1≤(2:ℝ)^(k^8+4):=one_le_pow₀ (by norm_num)
        push_cast
        have H1:=mul_le_mul_of_nonneg_right hC1 hlogA0
        have H2:=mul_le_mul hcoef hlogv hlogv0 (by positivity:(0:ℝ)≤2^(k^8+4))
        nlinarith only [H1,H2]
      _≤_:=hscale'
  have hH:2*v^(1/1000:ℝ)≤H:=by
    simpa only [pow_one,H] using compact_peng_separated v (1/3) (1/1000) 1 hvbig (by norm_num) (by norm_num)
  have hex:(6*v)^(3*k)*6*(k:ℝ)≤exp (H/2):=by
    have he:=Real.exp_le_exp.mpr (hPlog.trans (show v^(1/1000:ℝ)≤H/2 by linarith only [hH]))
    rwa [Real.exp_log hP] at he
  apply (div_le_iff₀ hy0).mpr
  have ht: exp (H/2)*exp (-H/2)=1:=by rw [←exp_add,show H/2+(-H/2)=0 by ring,exp_zero]
  have H1:=mul_le_mul_of_nonneg_right hfloor (exp_pos (-H/2)).le
  have H2:=mul_le_mul_of_nonneg_right hex (by norm_num:0≤(1/2:ℝ))
  have he2:exp H*exp (-H/2)=exp (H/2):=by rw [←exp_add];congr 1;ring
  rw [he2] at H1
  change (6*v)^(3*k)*3*k≤exp (-H/2)*(compactRhoCutoff N:ℝ)
  nlinarith only [H1,H2]
#print axioms compact_collision_scale_payment
end
end Erdos287.CompactPole
