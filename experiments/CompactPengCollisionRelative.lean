import CompactPengCollisionConcreteSum
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem compact_primeFactors_log_bound (q:ℕ) (hq:Squarefree q):
    (q.primeFactors.card:ℝ)≤2*log (q:ℝ):=by
  have hprod:(2:ℕ)^q.primeFactors.card≤q:=by
    calc
      _=∏ _p∈q.primeFactors,(2:ℕ):=(Finset.prod_const _).symm
      _≤∏ p∈q.primeFactors,p:=Finset.prod_le_prod (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
      _=q:=Nat.prod_primeFactors_of_squarefree hq
  have H:=Real.log_le_log (by positivity:0<(2:ℝ)^q.primeFactors.card) (show (2:ℝ)^q.primeFactors.card≤(q:ℝ) by exact_mod_cast hprod)
  rw [Real.log_pow] at H
  have h2:1/2≤Real.log 2:=by linarith [Real.log_two_gt_d9]
  nlinarith only [H,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q.primeFactors.card)]

/-- The small joint normalization pays all finite contact errors
relative to the physical integral lower bound. This does not bound
the independent prime-progression remainder. -/
theorem compact_collision_relative_payment (k:ℕ) (N:ℝ) (q:ℕ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N)
    (hq:Squarefree q) (hqN:(q:ℝ)≤N):
    (q.primeFactors.card:ℝ)*(k:ℝ)*exp (-((log N)^(1/3:ℝ))/2)*
      (k:ℝ)^(4*k)*(log N)^k*6*log N≤1/10^10:=by
  let v:=log N
  let H:=v^(1/3:ℝ)
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv0:0<v:=lt_of_lt_of_le (by positivity) hvbig
  have hv1:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hq0:0<(q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero
  have hcard:(q.primeFactors.card:ℝ)≤2*v:=(compact_primeFactors_log_bound q hq).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hq0 hqN) (by norm_num))
  let P:=12*10^10*(k:ℝ)^(4*k+1)
  have hP:0<P:=by positivity
  have hP1:1≤P:=by unfold P;exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk1)
  have hPlog:log P≤(2:ℝ)^(3*k^6):=by
    unfold P
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have hh:Real.log (12*10^10:ℝ)≤12*10^10:=Real.log_le_self (by norm_num)
    have hlogk:=Real.log_le_self hk0.le
    have hL:log (12*10^10:ℝ)+((4*k+1:ℕ):ℝ)*log (k:ℝ)≤12*10^10+(4*(k:ℝ)+1)*k:=by
      push_cast
      nlinarith only [hh,mul_le_mul_of_nonneg_left hlogk (by positivity:0≤4*(k:ℝ)+1)]
    apply hL.trans
    have hK: 12*10^10+(4*k+1)*k≤2^(3*k^6):=by
      have h1:12*10^10≤2^40:=by norm_num
      have h2:(4*k+1)*k≤(8*2^k)*2^k:=Nat.mul_le_mul (by nlinarith [Nat.lt_two_pow_self (n:=k)]) Nat.lt_two_pow_self.le
      have h3:40≤3+2*k:=by omega
      have h4:4+2*k≤3*k^6:=by
        have H:=Nat.le_self_pow (by decide:6≠0) k
        omega
      calc
        _≤2^40+(8*2^k)*2^k:=Nat.add_le_add h1 h2
        _≤2^(3+2*k)+2^(3+2*k):=Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) h3) (by rw [pow_add,show 2*k=k+k by omega,pow_add];norm_num;exact le_of_eq (by ring))
        _=2^(4+2*k):=by rw [show 4+2*k=3+2*k+1 by omega,pow_succ];ring
        _≤_:=Nat.pow_le_pow_right (by norm_num) h4
    exact_mod_cast hK
  have hp:=compact_peng_scale_from_M k (log P) 0 N (by omega) hPlog (by positivity) hscale
  have hcoef:((k+2:ℕ):ℝ)≤(2:ℝ)^(k^8+4):=by
    have hK:k+2≤2^(k^8+4):=by
      calc
        _≤4*2^k:=by have :=Nat.lt_two_pow_self (n:=k);omega
        _=2^(2+k):=by rw [pow_add];norm_num
        _≤_:=Nat.pow_le_pow_right (by norm_num) (by have :=Nat.le_self_pow (by decide:8≠0) k;omega)
    exact_mod_cast hK
  have hlogv:log v≤log (2+v):=log_le_log hv0 (by linarith)
  have hlogv0:0≤log v:=log_nonneg hv1
  have hlogP0:0≤log P:=log_nonneg hP1
  have hlogs:log (P*v^(k+2))≤v^(1/1000:ℝ):=by
    rw [log_mul hP.ne' (by positivity),Real.log_pow]
    calc
      _≤(2:ℝ)^(k^8+4)*(log P+0+log (2+v)):=by
        have hC1:1≤(2:ℝ)^(k^8+4):=one_le_pow₀ (by norm_num)
        have H1:=mul_le_mul_of_nonneg_right hC1 hlogP0
        have H2:=mul_le_mul hcoef hlogv hlogv0 (by positivity:(0:ℝ)≤2^(k^8+4))
        nlinarith only [H1,H2]
      _≤_:=hp
  have hH:2*v^(1/1000:ℝ)≤H:=by
    simpa only [pow_one,H] using compact_peng_separated v (1/3) (1/1000) 1 hvbig (by norm_num) (by norm_num)
  have hdec:P*v^(k+2)*exp (-H/2)≤1:=by
    rw [←exp_log (show 0<P*v^(k+2) by positivity),←exp_add]
    exact exp_le_one_iff.mpr (by linarith only [hlogs,hH])
  have H1:=mul_le_mul_of_nonneg_right hcard
    (show 0≤(k:ℝ)*exp (-H/2)*(k:ℝ)^(4*k)*v^k*6*v by positivity)
  have H2:(2*v)*((k:ℝ)*exp (-H/2)*(k:ℝ)^(4*k)*v^k*6*v)≤1/10^10:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<10^10)).mpr
    have he:(2*v)*((k:ℝ)*exp (-H/2)*(k:ℝ)^(4*k)*v^k*6*v)*10^10=P*v^(k+2)*exp (-H/2):=by
      unfold P
      rw [pow_succ (k:ℝ),pow_add v]
      norm_num
      ring
    rwa [he]
  have H3:=H1.trans H2
  change (q.primeFactors.card:ℝ)*(k:ℝ)*exp (-H/2)*(k:ℝ)^(4*k)*v^k*6*v≤_
  convert H3 using 1 <;> ring
#print axioms compact_primeFactors_log_bound
#print axioms compact_collision_relative_payment
end
end Erdos287.CompactPole
