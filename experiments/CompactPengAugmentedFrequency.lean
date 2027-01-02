import CompactPengTensorTail
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- The high-frequency scalar payment in Peng's SmallJointHighFrequency,
with two additional spare derivatives rather than the original single
spare derivative. The same power saving holds at the reduced dimension. -/
theorem compact_small_joint_frequency_decay (k m:ℕ) (hm:60*k+60≤m)
    (v:ℝ) (hv:2≤v) :
    (v^k*(1+v)^(12*k)*(2+v)^4)/(1+v^(1/3:ℝ))^(m-2)≤
      (2:ℝ)^(12*k+4)*v⁻¹ := by
  let H:=v^(1/3:ℝ)
  have hv0:0<v:=by linarith
  have hH:1≤H:=Real.one_le_rpow (by linarith) (by norm_num)
  have hc:H^3=v:=by dsimp [H];rw [←Real.rpow_mul_natCast hv0.le];norm_num
  have hnum:v^k*(1+v)^(12*k)*(2+v)^4≤(2:ℝ)^(12*k+4)*H^(39*k+12):=by
    calc
      _≤v^k*(2*v)^(12*k)*(2*v)^4:=by gcongr <;> linarith
      _=(2:ℝ)^(12*k+4)*v^(13*k+4):=by
        rw [show 13*k+4=k+12*k+4 by omega,pow_add,pow_add,pow_add,mul_pow,mul_pow]
        ring
      _=_:=by rw [←hc,←pow_mul];congr 1;ring
  have hden:H^(39*k+15)≤(1+H)^(m-2):=
    (pow_le_pow_right₀ hH (by omega)).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have hpay:(v^k*(1+v)^(12*k)*(2+v)^4)*v≤(2:ℝ)^(12*k+4)*(1+H)^(m-2):=by
    apply (mul_le_mul_of_nonneg_right hnum hv0.le).trans
    rw [←hc,mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hden) (by positivity)
  have hd0:0<(1+H)^(m-2):=by positivity
  calc
    _≤((2:ℝ)^(12*k+4)*(1+H)^(m-2)/v)/(1+H)^(m-2):=
      div_le_div_of_nonneg_right ((le_div_iff₀ hv0).mpr hpay) hd0.le
    _=_:=by field_simp

#print axioms compact_small_joint_frequency_decay
end Erdos287.CompactPole
