import CompactPengKernelFullFourier
import CompactPengKernelSafeDerivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
open MeasureTheory Set
open scoped FourierTransform
namespace Erdos287.CompactPole

noncomputable def compactSmallProfile (u : ℝ→ℝ) (a : ℝ) (t : ℝ) :=
  u (-4*t/a-1) * u (t/a-1)

/-- The auxiliary small-prime cutoff is identically one on its required
positive interval and has support on a bounded interval. -/
theorem compact_small_profile_one (u : ℝ→ℝ) (a t : ℝ)
    (ha:0<a) (ht:0≤t) (ht':t≤a) (hU:∀ x≤0,u x=1) :
    compactSmallProfile u a t=1 := by
  unfold compactSmallProfile
  rw [hU _ (by have : 0≤t/a:=div_nonneg ht ha.le; linarith [show -4*t/a = -4*(t/a) by ring]),
      hU _ (by have := (div_le_iff₀ ha).2 (show t≤1*a by simpa using ht'); linarith)]
  norm_num

theorem compact_small_profile_derivative (u:ℝ→ℝ) (a R t:ℝ) (n:ℕ)
    (ha:0<a) (hR:0≤R) (hu:ContDiff ℝ n u)
    (hU:∀ j≤n,∀ x:ℝ,|iteratedDeriv j u x|≤R^j) :
    |iteratedDeriv n (compactSmallProfile u a) t|≤(5*R/a)^n := by
  let f:ℝ→ℝ := fun x=>u (-4*x/a-1)
  let g:ℝ→ℝ := fun x=>u (x/a-1)
  have hf:ContDiff ℝ n f:=hu.comp (by fun_prop)
  have hg:ContDiff ℝ n g:=hu.comp (by fun_prop)
  have hF:∀ j≤n, |iteratedDeriv j f t|≤1*(4*R/a)^j:=by
    intro j hj
    have he:=kernel_shift_cutoff_bound u (-4/a) (-1) R n hu hR hU j hj t
    have heq:f=(fun x=>u ((-4/a)*x+(-1))):=by funext; dsimp [f]; congr 1; ring
    rw [heq]
    have hb:|(-4/a:ℝ)| * R=4*R/a:=by rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)]; ring
    rw [hb] at he
    simpa using he
  have hG:∀ j≤n, |iteratedDeriv j g t|≤1*(R/a)^j:=by
    intro j hj
    have he:=kernel_shift_cutoff_bound u (1/a) (-1) R n hu hR hU j hj t
    have heq:g=(fun x=>u ((1/a)*x+(-1))):=by funext; dsimp [g]; congr 1; ring
    rw [heq]
    have hb:|(1/a:ℝ)| * R=R/a:=by rw [abs_of_nonneg (by positivity)]; ring
    rw [hb] at he
    simpa using he
  have h:=kernel_leibniz_bound f g t 1 1 (4*R/a) (R/a) n
    (by norm_num) (by norm_num) (by positivity) (by positivity) hf.contDiffAt hg.contDiffAt hF hG
  change |iteratedDeriv n (fun x=>f x*g x) t|≤_
  rw [show 5*R/a=4*R/a+R/a by ring]
  simpa using h

theorem compact_small_profile_fourier (u:ℝ→ℝ) (a R w:ℝ) (n:ℕ)
    (ha:0<a) (ha':a≤1/2) (hR:0≤R) (hu:ContDiff ℝ n u)
    (hU:∀ j≤n,∀ x:ℝ,|iteratedDeriv j u x|≤R^j)
    (hEnd:∀ x≥1,u x=0) :
    (1+|w|)^n*‖𝓕 (fun t=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)) w‖≤
      4*2^n*(3*(1+5*R/a)^n) := by
  let P:=compactSmallProfile u a
  let F:ℝ→ℝ:=fun t=>Real.exp t*P t
  have hcP:ContDiff ℝ n P := (hu.comp (by fun_prop)).mul (hu.comp (by fun_prop))
  have hcF:ContDiff ℝ n F:=Real.contDiff_exp.mul hcP
  have hsF:tsupport F⊆Icc (-1:ℝ) 1:=by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hnot
    have hZ:F t=0:=by
      by_cases h:t < -1
      · have harg:1≤-4*t/a-1:=by
          have h' : 2*a≤-4*t := by linarith
          have hh:2≤-4*t/a := (le_div_iff₀ ha).2 (by simpa [mul_comm] using h')
          linarith
        change Real.exp t*(u (-4*t/a-1)*u (t/a-1))=0; rw [hEnd _ harg]; ring
      · have h':1<t:=by
          have ht': -1≤t:=le_of_not_gt h
          exact lt_of_not_ge (fun hh=>hnot ⟨ht',hh⟩)
        have harg:1≤t/a-1:=by
          have hh:2≤t/a := (le_div_iff₀ ha).2 (by linarith)
          linarith
        change Real.exp t*(u (-4*t/a-1)*u (t/a-1))=0; rw [hEnd _ harg]; ring
    exact ht hZ
  let D:=3*(1+5*R/a)^n
  have hD:0≤D:=by positivity
  have hBase:1≤1+5*R/a:=by linarith [show 0≤5*R/a by positivity]
  have hBound:∀ j≤n, ∀ t∈Icc (-1:ℝ) 1, |iteratedDeriv j F t|≤D:=by
    intro j hj t ht
    have hP:∀ i≤j,|iteratedDeriv i P t|≤1*(5*R/a)^i:=by
      intro i hi
      simpa [P] using compact_small_profile_derivative u a R t i ha hR
        (hu.of_le (by exact_mod_cast hi.trans hj)) (fun l hl=>hU l (hl.trans (hi.trans hj)))
    have he:=kernel_exp_derivative_bound P t 1 (5*R/a) j (by norm_num) (by positivity)
        (hcP.contDiffAt.of_le (by exact_mod_cast hj)) hP
    have hE:Real.exp t≤3:=(Real.exp_le_exp.mpr ht.2).trans Real.exp_one_lt_three.le
    calc
      _ ≤ Real.exp t*1*(1+5*R/a)^j := he
      _ ≤ 3*(1+5*R/a)^j := by rw [mul_one]; gcongr
      _ ≤ D := by unfold D; gcongr
  exact kernel_real_compact_fourier F n w D hcF hsF hD
    (fun t ht=>by simpa using hBound 0 (by omega) t ht) (hBound n le_rfl)

#print axioms compact_small_profile_one
#print axioms compact_small_profile_derivative
#print axioms compact_small_profile_fourier
end Erdos287.CompactPole
