import XingActualPhaseSum
import WeightedTargetFourier
open scoped BigOperators
namespace Erdos287

/-- The character of a reciprocal divisor in the common grid equals
the literal reciprocal phase. -/
theorem xing_cyclic_reciprocal_phase (Q n:ℕ) [NeZero Q] (f:ℤ)
    (hn:0<n) (hd:n∣Q) :
    ZMod.stdAddChar ((f:ZMod Q)*((Q/n:ℕ):ZMod Q)) =
      Complex.exp (2*(Real.pi:ℂ)*(((f:ℝ)/n:ℝ):ℂ)*Complex.I) := by
  have hcast:((f:ZMod Q)*((Q/n:ℕ):ZMod Q))= ((f*((Q/n:ℕ):ℤ):ℤ):ZMod Q):=by simp only [Int.cast_mul,Int.cast_natCast]
  rw [hcast,ZMod.stdAddChar_coe]
  have hQ:(0:ℂ)≠Q:=by exact_mod_cast (NeZero.ne Q).symm
  have hnC:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have hQC:((Q/n:ℕ):ℂ)*(n:ℂ)=Q:=by exact_mod_cast Nat.div_mul_cancel hd
  congr 1
  rw [Int.cast_mul,Int.cast_natCast]
  rw [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
  field_simp
  linear_combination (f:ℂ)*hQC

#print axioms xing_cyclic_reciprocal_phase
end Erdos287
