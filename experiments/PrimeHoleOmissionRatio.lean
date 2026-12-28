import PrimeHoleDensityTransfer
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Convert the explicit omission bound into a relative saving
against any positive-density prime-column family. -/
theorem prime_hole_relative_density (Q W:ℕ) (D E:ℕ) (hD:0<D) (hE:0<E)
    (hW:1<W) (J H:Finset ℕ)
    (hJ:(W:ℝ)/(E*Real.log (2*(W:ℝ)))≤J.card)
    (hH:(H.card:ℝ)≤(W:ℝ)/(D*Real.log (2*(W:ℝ)))):
    (D:ℝ)*(H.card:ℝ)≤(E:ℝ)*(J.card:ℝ) := by
  have hl:0<Real.log (2*(W:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*W by omega))
  have hDR:0<(D:ℝ):=by exact_mod_cast hD
  have hER:0<(E:ℝ):=by exact_mod_cast hE
  have hh: (D:ℝ)*(H.card:ℝ)≤(W:ℝ)/Real.log (2*(W:ℝ)):=by
    apply (le_div_iff₀ hl).2
    have hh: (H.card:ℝ)*((D:ℝ)*Real.log (2*(W:ℝ)))≤W:=(le_div_iff₀ (mul_pos hDR hl)).mp hH
    nlinarith
  have hj:(W:ℝ)/Real.log (2*(W:ℝ))≤(E:ℝ)*(J.card:ℝ):=by
    apply (div_le_iff₀ hl).2
    have hh:(W:ℝ)≤(J.card:ℝ)*((E:ℝ)*Real.log (2*(W:ℝ)):ℝ):=(div_le_iff₀ (mul_pos hER hl)).mp hJ
    nlinarith
  exact hh.trans hj
#print axioms prime_hole_relative_density
end Erdos287
