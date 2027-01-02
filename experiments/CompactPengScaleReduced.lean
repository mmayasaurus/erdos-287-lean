import CompactPengScaleUniform
import CompactPengScaleExponent
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- Equation (19) at the proposed smaller scale, provided the
two fixed bracket logarithms obey the original paper's bounds.
This does not change any later analytic hypotheses. -/
theorem compact_peng_scale_reduced (k:ℕ) (A B v:ℝ) (hk:12≤k)
    (hA:A≤(2:ℝ)^(3*k^6)) (hB:B≤(2:ℝ)^(3*k^6))
    (hv:(2:ℝ)^(1024*k^8-3)≤v) :
    (2:ℝ)^(k^8+4)*(A+B+Real.log (2+v))≤v^(1/1000:ℝ) := by
  let e:ℕ:=1024*k^8-3
  let v0:ℝ := (2:ℝ)^e
  let C:ℝ := 4*(2:ℝ)^(3*k^6)
  have hv0:0<v0:=by positivity
  have hk6:144≤k^6:=by
    have h1:k^2≤k^6:=Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hC:1000≤C:=by
    have hpow:(2:ℝ)^8≤(2:ℝ)^(3*k^6):=pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [C]
    norm_num at hpow
    linarith
  have hV:2≤v0:=by
    have he:1≤e:=by
      have hp:0<k^8:=by positivity
      dsimp [e];omega
    calc
      _ = (2:ℝ)^1:=by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
  have hlog:Real.log (2+v0)≤(e:ℝ)+1:=by
    have hh:2+v0≤2*v0:=by linarith
    have h:=Real.log_le_log (by positivity : 0<2+v0) hh
    rw [Real.log_mul (by norm_num: (2:ℝ)≠0) hv0.ne'] at h
    have hx:Real.log v0=(e:ℝ)*Real.log 2:=by rw [show v0=(2:ℝ)^e from rfl,Real.log_pow]
    rw [hx] at h
    have h2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
    nlinarith [mul_nonneg (show 0≤(e:ℝ) by positivity) (show 0≤1-Real.log 2 by linarith)]
  have hlog2:(e:ℝ)+1≤(2:ℝ)^(3*k^6):=by
    have he:1024*k^8+1≤2^(3*k^6):=by
      have hK (j:ℕ):j≤2^j:=by
        induction j with
        | zero=>simp
        | succ j ih=>
          have hp:0<2^j:=by positivity
          rw [pow_succ];omega
      have hP:1024*k^8≤2^(10+8*k):=by
        calc
          _ ≤ 1024*(2^k)^8:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hK k) _)
          _ = _ := by rw [←pow_mul,pow_add];norm_num; rw [Nat.mul_comm]
      have hE:10+8*k+1≤3*k^6:=by
        have hh:k^2≤k^6:=Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have hb:2^(10+8*k+1)≤2^(3*k^6):=Nat.pow_le_pow_right (by norm_num) hE
      rw [pow_succ] at hb
      have hp:0<2^(10+8*k):=by positivity
      omega
    have hh:e+1≤1024*k^8+1:=by dsimp [e];omega
    exact_mod_cast hh.trans he
  have hbudget:(2:ℝ)^(k^8+4)*C≤v0^(1/1000:ℝ):=by
    have hE:=compact_peng_scale_exponent k hk
    have heR:(1000:ℝ)*((k^8+3*k^6+6:ℕ):ℝ)<(e:ℝ):=by
      exact_mod_cast hE
    have hE':((k^8+3*k^6+6:ℕ):ℝ)≤(e:ℝ)/1000:=by linarith
    have hP:((2:ℝ)^(k^8+4))*C=(2:ℝ)^(k^8+3*k^6+6):=by
      unfold C
      rw [show k^8+3*k^6+6=(k^8+4)+2+3*k^6 by omega,pow_add,pow_add]
      norm_num
      ring
    rw [hP,show v0=(2:ℝ)^e from rfl]
    calc
      _ = (2:ℝ)^((k^8+3*k^6+6:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2:ℝ)^((e:ℝ)*(1/1000)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2:ℝ)^e)^(1/1000:ℝ) := Real.rpow_natCast_mul (by norm_num) _ _
  exact compact_peng_scale_propagate v v0 A B C ((2:ℝ)^(k^8+4)) hv0 hv hC (by positivity)
    (by dsimp [C];linarith [hlog.trans hlog2]) hbudget

#print axioms compact_peng_scale_reduced
end Erdos287.CompactPole
