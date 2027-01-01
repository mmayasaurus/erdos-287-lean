import CompactPengKernelInnerPairs
import CompactPengKernelMeasureRetention
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval ENNReal
namespace Erdos287.CompactPole

/-- On the same good outer event, the entire inner rectangular
integral with positive inverse-coordinate weights is unchanged,
for either one or two inner coordinates. -/
theorem kernel_inner_integral_exact (m r n:ℕ) (u:ℝ→ℝ) (x:Fin m→ℝ)
    (h δ:ℝ) (hr:r≤2) (hm:m+r≤n+1)
    (hu0:∀ t≤0,u t=1) (hu1:∀ t≥1,u t=0)
    (hx:∀ i,0≤x i ∧ x i≤n)
    (hh:0≤h)
    (hgood:h*(∑ i:Fin m,x i)≤(995/1000)*δ)
    (hroom:4*h*(n+1:ℝ)≤(5/1000)*δ) :
    (∫ y, tensorPartition (n:=n) u (Fin.append x (fun i=>y i-1)) h δ *
      (∏ i:Fin r,(y i)⁻¹) ∂(Measure.pi (fun _:Fin r=>volume.restrict (Ioc (1:ℝ) (n+1:ℝ)))))
      = (Real.log (n+1:ℝ))^r := by
  let k:ℝ := n+1
  let ν : Measure (Fin r→ℝ) := Measure.pi (fun _:Fin r=>volume.restrict (Ioc 1 k))
  have hkn:1≤k:=by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hae : ∀ᵐ y ∂ν,∀ i:Fin r,y i∈Ioc 1 k := by
    -- Product of restricted measures is supported on the rectangle.
    unfold ν
    rw [←Measure.restrict_pi_pi (μ:=fun _:Fin r=>(volume:Measure ℝ))]
    exact (ae_restrict_mem (MeasurableSet.univ_pi (fun _=>measurableSet_Ioc))).mono (fun y hy i=>hy i (mem_univ i))
  calc
    _ = ∫ y,∏ i:Fin r,(y i)⁻¹ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hae] with y hy
      have hyy (i:Fin r):0≤y i-1 ∧ y i-1≤n := by
        have hi:=hy i
        have h2:y i≤k:=hi.2
        dsimp [k] at h2
        exact ⟨by linarith [hi.1],by linarith⟩
      rw [kernel_inner_rectangle m r n u x (fun i=>y i-1) h δ hr hm hu0 hu1 hx hyy hh hgood hroom,one_mul]
    _ = (∫ y, y⁻¹ ∂volume.restrict (Ioc 1 k))^r := by
      unfold ν
      rw [integral_fintype_prod_eq_pow]
      simp
    _ = _ := by
      rw [←intervalIntegral.integral_of_le hkn, integral_inv_of_pos (by norm_num) (by linarith)]
      simp [k]

#print axioms kernel_inner_integral_exact
end Erdos287.CompactPole
