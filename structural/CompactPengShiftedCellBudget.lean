import CompactPengPrimitiveMellinEnvelope
import CompactPengKernelCellShifts
import CompactPengNormalizedEnvelopeNat
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory
open scoped FourierTransform Nat
set_option maxHeartbeats 1000000
/-- Separate the algebraic normalization payment from the derivative proof,
so the exact Fourier envelope can be used without large elaboration. -/
theorem compact_angular_budget (m:ℕ) (a b:ℝ) (ha:0≤a) (hab:a≤b) (hb:0≤b) :
    (8:ℝ)^m*(96*2^m*(m !:ℕ)*a^m)≤96*16^m*(m !:ℕ)*b^m:=by
  have he:(8:ℝ)^m*(96*2^m*(m !:ℕ)*a^m)=96*16^m*(m !:ℕ)*a^m:=by
    rw [show (16:ℝ)=8*2 by norm_num,mul_pow];ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by positivity)

theorem compact_cell_bound_from_shift (P:ℝ→ℂ) (m:ℕ) (a b:ℝ)
    (ha:0≤a) (hab:a≤b) (hb:0≤b)
    (h:∀ w,(1+|w|)^m*‖𝓕 (fun t:ℝ=>(Real.exp t:ℂ)*P t) w‖≤96*2^m*(m !:ℕ)*a^m) :
    ∀ s,(1+|s|)^m*‖compactPrimitiveMellin P s‖≤96*16^m*(m !:ℕ)*b^m:=by
  intro s
  exact (compact_primitive_mellin_envelope P m _ h s).trans (compact_angular_budget m a b ha hab hb)
#print axioms compact_angular_budget
#print axioms compact_cell_bound_from_shift
end
end Erdos287.CompactPole
