import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Approximation becomes exact when the remaining rational grid
has mesh strictly larger than the approximation error. -/
theorem near_integer_exact_grid (x:ℚ) (D:ℕ) (hD:0<D)
    (hgrid:∃ n:ℤ,x=(n:ℚ)/D) (herr:|x-1|<(1:ℚ)/D) : x=1 := by
  obtain ⟨n,rfl⟩:=hgrid
  have hDq:(0:ℚ)<D:=by exact_mod_cast hD
  rw [div_sub_one hDq.ne',abs_div,abs_of_pos hDq] at herr
  have h:|(n:ℚ)-(D:ℚ)|<1:=(div_lt_div_iff_of_pos_right hDq).mp herr
  have hZ:|n-(D:ℤ)|<1:=by exact_mod_cast h
  have he:n=(D:ℤ):=by have hh:=abs_lt.mp hZ;omega
  rw [he,Int.cast_natCast,div_self hDq.ne']

/-- A reciprocal target near one but not equal to it requires a
residual denominator at least the reciprocal error bound. -/
theorem nonexact_target_grid_lower (x:ℚ) (D a J:ℕ)
    (hD:0<D) (ha:0<a) (hgrid:∃ n:ℤ,x=(n:ℚ)/D)
    (herr:|x-1|≤((J+1:ℕ):ℚ)/a) (hne:x≠1) :
    a≤D*(J+1) := by
  by_contra! h
  apply hne
  apply near_integer_exact_grid x D hD hgrid
  apply herr.trans_lt
  apply (div_lt_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hD)).2
  push_cast
  simpa using (show ((J:ℚ)+1)*(D:ℚ)<a by exact_mod_cast (by nlinarith : (J+1)*D<a))
#print axioms near_integer_exact_grid
#print axioms nonexact_target_grid_lower
end Erdos287
