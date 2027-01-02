import CompactPengKernelFirstCell
import CompactPengShiftedCellBudget
import CompactPengKernelDerivativeTransfer
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory
open scoped FourierTransform Nat
set_option maxHeartbeats 1000000
/-- Explicit common raw constant. This is the bound paid by the
separate angular-frequency budget. -/
def compactRawConstant (k:ℕ):ℝ :=
  let m:=60*k+60
  96*2^m*(m !:ℕ)*(1+(18*(m+1:ℕ)+2)*(k:ℝ)^3)^m

theorem compact_raw_constant_nonneg (k:ℕ):0≤compactRawConstant k:=by unfold compactRawConstant;positivity

theorem compact_raw_constant_payment (k:ℕ) (hk:2000≤k) :
    (8:ℝ)^(60*k+60)*compactRawConstant k≤(2:ℝ)^(k^3):=by
  let m:=60*k+60
  have hN:=kernel_normalized_envelope_nat k hk
  have hC:(96:ℝ)*16^m*(m !:ℕ)*(1+(18*(m+1:ℕ)+2)*(k:ℝ)^3)^m≤(2:ℝ)^(k^3):=by exact_mod_cast hN
  change (8:ℝ)^m*(96*2^m*(m !:ℕ)*(1+(18*(m+1:ℕ)+2)*(k:ℝ)^3)^m)≤_
  exact (compact_angular_budget m _ _ (by positivity) le_rfl (by positivity)).trans hC

/-- A fixed envelope transfer; no dependence on the marks or cell label. -/
theorem compact_raw_cell_bound (k:ℕ) (u:ℝ→ℝ) (h a c b:ℝ)
    (hh:0<h) (hh1:h≤2) (hInv:h⁻¹≤(k:ℝ)^3) (hb:b≤1)
    (hab:1≤b/h+a) (hcb:1≤b/h+c)
    (hu:ContDiff ℝ (60*k+60:ℕ) u) (hU:∀ t≥1,u t=0)
    (hD:∀ j≤60*k+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*k+61:ℕ):ℝ)^j) (w:ℝ) :
    (1+|w|)^(60*k+60)*‖𝓕 (fun t:ℝ=>((Real.exp t*kernelExtPrimitive (kernelSafeCell u h a c) u h b t:ℝ):ℂ)) w‖≤compactRawConstant k :=by
  let m:=60*k+60
  let R:ℝ:=2*(m+1:ℕ)
  have hscale:1≤(5*R+2)/h:=by
    apply (le_div_iff₀ hh).2
    have hR:0≤R:=by positivity
    linarith
  have he:=kernel_two_shift_fourier u h a c b R m w hh hh1 hb (by positivity) hscale hab hcb hu hU (fun j hj x=>hD j hj x)
  have hbase:1+(9*R+2)/h≤1+(18*(m+1:ℕ)+2)*(k:ℝ)^3:=by
    rw [div_eq_mul_inv]
    have hE:9*R+2=18*(m+1:ℕ)+2:=by dsimp [R];ring
    rw [hE]
    gcongr
  have hmono:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤1+(9*R+2)/h) hbase m)
    (by positivity : 0≤(96:ℝ)*2^m*(m !:ℕ))
  exact he.trans hmono
#print axioms compact_raw_constant_payment
#print axioms compact_raw_cell_bound
end
end Erdos287.CompactPole
