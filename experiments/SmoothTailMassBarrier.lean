import Mathlib.Tactic

/-! A finite quantitative obstruction for a smooth-only terminal correction, inspired by
Croot, "On Unit Fractions with Denominators in Short Intervals", Prop. 2.
The smooth-number density estimate is an external hypothesis, not proved here. -/
theorem smooth_tail_mass_barrier
    (M T r k rho delta : ℚ)
    (hM : 0 < M) (hT : M ≤ T) (hr : 0 < r)
    (hrho : 0 ≤ rho) (hd : 0 < delta)
    (hdensity : 2 * rho ≤ 1 - delta)
    (hsmall : 4 * r ≤ delta)
    (hlarge : 1 < delta * r * M)
    (hmassLower : r * M ≤ k)
    (hmassUpper : k ≤ r * T)
    (hgap : T - M ≤ 2 * k)
    (hcount : k ≤ rho * (T - M + 1)) : False := by
  have hdelta : delta ≤ 1 := by linarith
  have hpos : 0 < 1 - 2 * r := by linarith
  have hTM : (1 - 2 * r) * T ≤ M := by linarith
  have hct : r * M ≤ rho * (2 * r * T + 1) := by
    calc
      r * M ≤ k := hmassLower
      _ ≤ rho * (T - M + 1) := hcount
      _ ≤ rho * (2 * r * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ hrho
        linarith
  have h1 := mul_le_mul_of_nonneg_left hct hpos.le
  have h2 := mul_le_mul_of_nonneg_left hTM (show 0 ≤ 2 * rho * r by positivity)
  have h3 : r * M * (1 - 2 * r - 2 * rho) ≤ rho * (1 - 2 * r) := by
    nlinarith only [h1, h2]
  have h4 : delta / 2 ≤ 1 - 2 * r - 2 * rho := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ r * M by positivity)
  have h6 : rho * (1 - 2 * r) ≤ 1/2 := by
    have hh := mul_nonneg hrho hr.le
    nlinarith
  nlinarith only [h3, h5, h6, hlarge]

#print axioms smooth_tail_mass_barrier
