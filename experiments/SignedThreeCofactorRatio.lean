import Mathlib.Tactic
/-- Three distinct positive cofactors cannot partition into equal
reciprocal masses when their ratio is at most two. -/
theorem three_cofactor_no_equal_mass (u v w : ℚ)
    (hu : 0<u) (hv : u<v) (hw : v<w) (hr : w≤2*u) :
    1/u≠1/v+1/w := by
  intro h
  have h1 : 1/(2*u)<1/v := by
    apply one_div_lt_one_div_of_lt
    · linarith
    · linarith
  have h2 : 1/(2*u)≤1/w := by
    exact one_div_le_one_div_of_le (by linarith) hr
  have h3 : 1/(2*u)+1/(2*u)=1/u := by
    field_simp
    <;> ring
  linarith
#print axioms three_cofactor_no_equal_mass
/-- Four sites cannot have a one-vs-three equal mass partition when
the span ratio is at most three and the four cofactors are distinct. -/
theorem four_cofactor_no_singleton_mass (u v w z : ℚ)
    (hu : 0<u) (hv : u<v) (hw : v<w) (hz : w<z) (hr : z≤3*u) :
    1/u≠1/v+1/w+1/z := by
  intro h
  have h1 : 1/(3*u)<1/v := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have h2 : 1/(3*u)≤1/w := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h3 : 1/(3*u)≤1/z := one_div_le_one_div_of_le (by linarith) hr
  have hh : 1/(3*u)+1/(3*u)+1/(3*u)=1/u := by
    field_simp
    <;> ring
  linarith
#print axioms four_cofactor_no_singleton_mass
