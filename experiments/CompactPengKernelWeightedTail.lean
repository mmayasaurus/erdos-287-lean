import Mathlib.Tactic
namespace Erdos287.CompactPole
noncomputable section
open Classical
open scoped BigOperators
/-- Finite weighted Chebyshev bound, with a one-sided cutoff.
This works for quadrature/discrete product models, not yet the continuum
probability distribution used by the analytic kernel. -/
theorem weighted_kernel_bad_mass {ι:Type*} [DecidableEq ι]
    (S:Finset ι) (w X:ι→ℝ) (mean cut var:ℝ)
    (hw:∀ i∈S,0≤w i)
    (hc:mean<cut)
    (hv:∑ i∈S,w i*(X i-mean)^2≤var) :
    ∑ i∈S.filter (fun i=>cut<X i),w i ≤ var/(cut-mean)^2 := by
  classical
  have hd:0<(cut-mean)^2:=sq_pos_of_pos (sub_pos.mpr hc)
  apply (le_div_iff₀ hd).2
  calc
    _ = ∑ i∈S.filter (fun i=>cut<X i),w i*(cut-mean)^2 := by rw [Finset.sum_mul]
    _ ≤ ∑ i∈S.filter (fun i=>cut<X i),w i*(X i-mean)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := Finset.mem_filter.mp hi
      apply mul_le_mul_of_nonneg_left _ (hw i hm.1)
      nlinarith [mul_nonneg (show 0≤X i-cut by linarith [hm.2])
        (show 0≤X i+cut-2*mean by linarith [hm.2])]
    _ ≤ ∑ i∈S,w i*(X i-mean)^2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>mul_nonneg (hw i hi) (sq_nonneg _))
    _ ≤ var := hv

theorem weighted_kernel_tight_tail {ι:Type*} [DecidableEq ι]
    (S:Finset ι) (w X:ι→ℝ) (mean δ ell:ℝ)
    (hw:∀ i∈S,0≤w i) (hd:0<δ) (he:0<ell)
    (hm:mean≤(99/100)*δ)
    (hv:∑ i∈S,w i*(X i-mean)^2≤((99/100)*δ/ell)^2) :
    ∑ i∈S.filter (fun i=>(995/1000)*δ<X i),w i ≤ 39204/ell^2 := by
  classical
  have hc:mean<(995/1000)*δ:=by linarith
  have h := weighted_kernel_bad_mass S w X mean ((995/1000)*δ) (((99/100)*δ/ell)^2) hw hc hv
  apply h.trans
  have hden : 0<((995/1000)*δ-mean)^2 := sq_pos_of_pos (sub_pos.mpr hc)
  apply (div_le_iff₀ hden).2
  have hden2 : ((5/1000)*δ)^2 ≤ ((995/1000)*δ-mean)^2 := by
    nlinarith [mul_nonneg (show 0≤(99/100)*δ-mean by linarith)
      (show 0≤δ-mean by linarith)]
  have pos : 0≤39204/ell^2 := by positivity
  calc
    _ = (39204/ell^2)*((5/1000)*δ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden2 pos

#print axioms weighted_kernel_bad_mass
#print axioms weighted_kernel_tight_tail
end
end Erdos287.CompactPole
