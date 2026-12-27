import CenteredTiltCore
open scoped BigOperators
namespace Erdos287
open AddChar

theorem centered_tilt_factor (u t:ℝ) :
    centeredTilt u t=Complex.exp (((-u*t:ℝ):ℂ)*Complex.I) *
      ((u:ℂ)*Complex.exp ((t:ℂ)*Complex.I)+(1-(u:ℂ))) := by
  unfold centeredTilt
  have h:(((1-u)*t:ℝ):ℂ)*Complex.I =
      (((-u*t:ℝ):ℂ)*Complex.I)+(t:ℂ)*Complex.I:=by push_cast;ring
  rw [h,Complex.exp_add]
  ring

/-- Actual character phase in the residue inversion is the real
centered product when the target equals the weighted mean. -/
theorem tilted_center_transfer (Q:ℕ) [NeZero Q] (J:Finset ℕ) (w:ℕ→ℕ)
    (u:ℕ→ℝ) (k:ℕ) (h:ℤ)
    (hm:∑ j∈J,u j*(w j:ℝ)=k):
    tiltedFrequency Q J (fun j=>(w j:ZMod Q)) u (k:ZMod Q) (h:ZMod Q) =
      ∏ j∈J,centeredTilt (u j) (2*Real.pi*(h:ℝ)*(w j:ℝ)/Q) := by
  let T:=fun j:ℕ=>2*Real.pi*(h:ℝ)*(w j:ℝ)/Q
  have hchar:∀ j:ℕ,ZMod.stdAddChar ((h:ZMod Q)*(w j:ZMod Q)) =
      Complex.exp ((T j:ℂ)*Complex.I):=by
    intro j
    rw [←Int.cast_natCast,←Int.cast_mul,ZMod.stdAddChar_coe]
    congr 1
    dsimp [T]
    push_cast
    ring
  have hneg:ZMod.stdAddChar (-((h:ZMod Q)*(k:ZMod Q))) =
      Complex.exp (((-2*Real.pi*(h:ℝ)*(k:ℝ)/Q:ℝ):ℂ)*Complex.I):=by
    rw [←Int.cast_natCast,←Int.cast_mul,←Int.cast_neg,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  unfold tiltedFrequency
  simp_rw [hchar,centered_tilt_factor]
  rw [hneg,Finset.prod_mul_distrib,←Complex.exp_sum]
  congr 2
  have hsum:∑ j∈J,-u j*T j= -2*Real.pi*(h:ℝ)*(k:ℝ)/Q:=by
    calc
      _ = (-2*Real.pi*(h:ℝ)/Q)*∑ j∈J,u j*(w j:ℝ):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [T]
        ring
      _ = _:=by rw [hm];ring
  rw [←Finset.sum_mul,←Complex.ofReal_sum,hsum]

theorem tilted_core_real_positive (Q:ℕ) [NeZero Q] (J:Finset ℕ) (w:ℕ→ℕ)
    (u:ℕ→ℝ) (k:ℕ) (h:ℤ)
    (hm:∑ j∈J,u j*(w j:ℝ)=k)
    (hu:∀ j∈J,0≤u j∧u j≤1)
    (ht:∀ j∈J,|2*Real.pi*(h:ℝ)*(w j:ℝ)/Q|≤1)
    (hc:∑ j∈J,|2*Real.pi*(h:ℝ)*(w j:ℝ)/Q|^3/3<Real.log 2):
    0<(tiltedFrequency Q J (fun j=>(w j:ZMod Q)) u (k:ZMod Q) (h:ZMod Q)).re := by
  rw [tilted_center_transfer Q J w u k h hm]
  exact centered_tilt_product_positive J u _ hu ht hc
#print axioms tilted_center_transfer
#print axioms tilted_core_real_positive
end Erdos287
