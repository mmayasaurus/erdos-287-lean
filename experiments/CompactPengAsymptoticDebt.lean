import CompactPengQuantitativeDebt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Asymptotics
open scoped Topology BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- Absorption of the fixed divisor envelope constant into a power.
For every t, any real nonnegative weight whose t-th power is ≤A*M
is eventually bounded by M^(2/t). -/
theorem eventually_weight_root_bound (A:ℝ) (hA:0≤A) (t:ℕ) (ht:0<t):
    ∀ᶠ M:ℝ in atTop,∀ w:ℝ,0≤w→w^t≤A*M→w≤M^(2/(t:ℝ)) := by
  filter_upwards [eventually_ge_atTop (max A 1)] with M hM
  intro w hw h
  have hM0:0<M:=by have :=(le_max_right A 1).trans hM;linarith
  have hAM:A≤M:=(le_max_left A 1).trans hM
  have hsq:w^t≤M^2:=h.trans (by nlinarith [mul_le_mul_of_nonneg_right hAM hM0.le])
  have hp:(M^(2/(t:ℝ)))^t=M^2:=by
    rw [←Real.rpow_mul_natCast hM0.le]
    have ht':(t:ℝ)≠0:=by exact_mod_cast ht.ne'
    rw [show 2/(t:ℝ)*(t:ℝ)=2 by field_simp]
    norm_num
  rw [←hp] at hsq
  exact (pow_le_pow_iff_left₀ hw (Real.rpow_nonneg hM0.le _) ht.ne').mp hsq

/-- Conditional analytic consequence of positive sieve success weight:
a fixed polylogarithmic loss and a subpower envelope still leave
a polynomial number of denominator-prime factors. The sieve
inputs remain explicit hypotheses. -/
theorem eventually_polylog_contact_debt (c W:ℝ) (hc:0<c) (hW:0<W) (d t K:ℕ)
    (ht:0<t) (hK:0<K):
    ∀ᶠ M:ℝ in atTop,∀ e:ℕ,
      0≤(e:ℝ)→
      c*M/(Real.log M)^d≤(2*(K:ℝ)*e)*W*M^(1/(t:ℝ))→
      M^(1-2/(t:ℝ))≤(e:ℝ) := by
  have ht':0<(t:ℝ):=by exact_mod_cast ht
  let C:=2*(K:ℝ)*W/c
  have hC:0≤C:=by dsimp [C];positivity
  have hlittle:∀ᶠ M:ℝ in atTop,C*(Real.log M)^d≤M^(1/(t:ℝ)):=by
    have h := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) (by positivity:0<1/(t:ℝ))).const_mul_left C).bound (by norm_num:(0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with M h hM
    rw [one_mul,Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (Real.log_nonneg hM.le) _)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
    simpa using h
  filter_upwards [hlittle,eventually_gt_atTop (1:ℝ)] with M hlog hM
  intro e he h
  have hM0:0<M:=by linarith
  have hlog0:0<Real.log M:=Real.log_pos hM
  have hpow0:0<M^(1/(t:ℝ)):=Real.rpow_pos_of_pos hM0 _
  have h1:= (div_le_iff₀ (pow_pos hlog0 d)).mp h
  have h2:M≤(e:ℝ)*(C*(Real.log M)^d)*M^(1/(t:ℝ)):=by
    apply (mul_le_mul_iff_right₀ hc).mp
    dsimp [C]
    rw [show c*((e:ℝ)*(2*(K:ℝ)*W/c*(Real.log M)^d)*M^(1/(t:ℝ))) =
        ((2*(K:ℝ)*e)*W*M^(1/(t:ℝ)))*(Real.log M)^d by field_simp <;> ring]
    exact h1
  have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog he) hpow0.le
  have h4:M≤(e:ℝ)*M^(2/(t:ℝ)):=by
    calc
      _≤_:=h2
      _≤_:=h3
      _=_:=by rw [mul_assoc,←Real.rpow_add hM0];congr 1 <;> ring
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hM0 (2/(t:ℝ)))).mp
  rw [←Real.rpow_add hM0,show 2/(t:ℝ)+(1-2/(t:ℝ))=1 by ring,Real.rpow_one]
  simpa [mul_comm] using h4
#print axioms eventually_weight_root_bound
#print axioms eventually_polylog_contact_debt
end Erdos287.CompactPole
