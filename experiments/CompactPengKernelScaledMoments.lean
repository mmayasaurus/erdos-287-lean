import Mathlib.MeasureTheory.Group.Integral
import CompactPengKernelMomentComparison
import CompactPengKernelScale
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators Interval
namespace Erdos287.CompactPole
/-- Original tensor function in dimensionless t/h coordinates;
each coordinate must be positive. The fullMoment uses the
translated coordinate 1+t/h. -/
noncomputable def splitKernel (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ)
    (x:Fin m→ℝ) (y:Fin r→ℝ) : ℝ :=
  (Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))).indicator
    (fun x=>(Set.univ.pi (fun _:Fin r=>Ioi (1:ℝ))).indicator
      (fun y=>tensorPartition (n:=n) u (Fin.append (fun i=>x i-1) (fun i=>y i-1)) h δ*
        (∏ i:Fin r,(y i)⁻¹)*(∏ i:Fin m,(x i)⁻¹)) y) x

theorem split_kernel_moment_eq (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) :
    (∫ x:(Fin m→ℝ),(∫ y:(Fin r→ℝ),splitKernel m r n u h δ x y)^2)=
      fullMoment m r n u h δ := by
  classical
  unfold fullMoment
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx:x∈Set.univ.pi (fun _:Fin m=>Ioi (1:ℝ))
  · have hI:(∫ y:(Fin r→ℝ),splitKernel m r n u h δ x y) =
      fullMarginal m r n u h δ x*(∏ i:Fin m,(x i)⁻¹) := by
      unfold splitKernel fullMarginal
      simp only [Set.indicator_of_mem hx]
      rw [←integral_mul_const]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy:y∈Set.univ.pi (fun _:Fin r=>Ioi (1:ℝ))
      · simp [hy]
      · simp [hy]
    dsimp
    rw [hI,Set.indicator_of_mem hx,mul_pow,←Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [zpow_neg]
    norm_num
  · simp [splitKernel,hx]

/-- Translating each coordinate by one does not change its integral. -/
theorem kernel_integral_translate (m:ℕ) (f:(Fin m→ℝ)→ℝ) :
    (∫ x:(Fin m→ℝ), f (fun i=>x i+1))=∫ x:(Fin m→ℝ),f x := by
  have hh := integral_add_right_eq_self (μ:=(volume:Measure (Fin m→ℝ))) f (fun _=>1)
  exact hh

theorem actual_scaled_moment_eq (m r n:ℕ) (u:ℝ→ℝ) (h δ:ℝ) (hh:0≤h) :
    (∫ x:(Fin m→ℝ), (∫ y:(Fin r→ℝ),
      splitKernel m r n u h δ (fun i=>h⁻¹*x i+1) (fun i=>h⁻¹*y i+1))^2)
      = h^(m+2*r)*fullMoment m r n u h δ := by
  let f := fun (x:Fin m→ℝ) (y:Fin r→ℝ)=>splitKernel m r n u h δ (fun i=>x i+1) (fun i=>y i+1)
  rw [←split_kernel_moment_eq m r n u h δ]
  have hS := kernel_marginal_scale m r h hh f
  change _ = _
  rw [show (∫ x:(Fin m→ℝ),(∫ y:(Fin r→ℝ),
    splitKernel m r n u h δ (fun i=>h⁻¹*x i+1) (fun i=>h⁻¹*y i+1))^2)
    = h^(m+2*r)*(∫ x:(Fin m→ℝ),(∫ y:(Fin r→ℝ),f x y)^2) from hS]
  congr 1
  have hY (x:Fin m→ℝ): (∫ y:(Fin r→ℝ),f x y)=
      ∫ y:(Fin r→ℝ),splitKernel m r n u h δ (fun i=>x i+1) y:=
    kernel_integral_translate r (splitKernel m r n u h δ (fun i=>x i+1))
  simp_rw [hY]
  exact kernel_integral_translate m (fun x=>(∫ y:(Fin r→ℝ),splitKernel m r n u h δ x y)^2)

#print axioms split_kernel_moment_eq
#print axioms kernel_integral_translate
#print axioms actual_scaled_moment_eq
end Erdos287.CompactPole
