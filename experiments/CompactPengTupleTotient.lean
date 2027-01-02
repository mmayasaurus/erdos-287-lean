import CompactPengPairTotient
import CompactPengEulerMajorant
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic
open MeasureTheory
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem integral_count_eq_tsum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {f : α → ℝ} (hf : Integrable f Measure.count) : (∫ x, f x ∂Measure.count) = ∑' x, f x := by
  rw [integral_countable hf]
  simp

def tupleTotientMajorant (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) : ℝ :=
  ∏ j, pairTotientMajorant ε (x.1 j, x.2 j)

theorem tupleTotientMajorant_nonneg (k : ℕ) (ε : ℝ) (x : (Fin k → ℕ) × (Fin k → ℕ)) :
    0 ≤ tupleTotientMajorant k ε x := Finset.prod_nonneg fun _ _ ↦ pairTotientMajorant_nonneg _ _

theorem tupleTotientMajorant_summable (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (tupleTotientMajorant k ε) := by
  have hcount : Measure.pi (fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hi : Integrable (pairTotientMajorant ε) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pairTotientMajorant_nonneg ε _)] using pairTotientMajorant_summable hε
  have hprod := Integrable.fintype_prod (μ := fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) (fun _ ↦ hi)
  rw [hcount] at hprod
  have hs : Summable (fun x : Fin k → ℕ × ℕ ↦ ∏ i, pairTotientMajorant ε (x i)) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pairTotientMajorant_nonneg ε _)]
      using integrable_count_iff.mp hprod
  let F : ((Fin k → ℕ) × (Fin k → ℕ)) → Fin k → ℕ × ℕ := fun x i ↦ (x.1 i, x.2 i)
  have hF : Function.Injective F := by
    intro x y hxy
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun hxy i)
    · funext i
      exact congrArg Prod.snd (congrFun hxy i)
  exact hs.comp_injective hF

theorem tupleTotientMajorant_tsum_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∑' x : (Fin k → ℕ) × (Fin k → ℕ), tupleTotientMajorant k ε x) =
      (∑' x : ℕ × ℕ, pairTotientMajorant ε x) ^ k := by
  let e : ((Fin k → ℕ) × (Fin k → ℕ)) ≃ (Fin k → ℕ × ℕ) :=
    ⟨fun x i ↦ (x.1 i, x.2 i), fun x ↦ (fun i ↦ (x i).1, fun i ↦ (x i).2),
      (by intro x; rfl), (by intro x; funext i; rfl)⟩
  have hcount : Measure.pi (fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp
  have hi : Integrable (pairTotientMajorant ε) Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pairTotientMajorant_nonneg ε _)] using pairTotientMajorant_summable hε
  have hpi := Integrable.fintype_prod (μ := fun _ : Fin k ↦ (Measure.count : Measure (ℕ × ℕ))) (fun _ ↦ hi)
  rw [hcount] at hpi
  calc
    _ = ∑' x : Fin k → ℕ × ℕ, ∏ i, pairTotientMajorant ε (x i) := e.tsum_eq _
    _ = ∫ x : Fin k → ℕ × ℕ, ∏ i, pairTotientMajorant ε (x i) ∂Measure.count := (integral_count_eq_tsum hpi).symm
    _ = ∏ _i : Fin k, ∫ x, pairTotientMajorant ε x ∂Measure.count := by
      rw [← hcount]
      exact integral_fintype_prod_eq_prod (fun _ ↦ pairTotientMajorant ε)
    _ = _ := by rw [integral_count_eq_tsum hi]; simp

theorem compact_actual_tuple_euler_bound {α:Type*} (k:ℕ) (v:ℝ)
    (E:ℂ) (D:α→ℂ) (assembly:α→(Fin k→ℕ)×(Fin k→ℕ))
    (hv:1≤v) (hD:Summable (fun a=>‖D a‖))
    (hInj:Function.Injective assembly)
    (hLocal:∀ a,‖D a‖≤tupleTotientMajorant k v⁻¹ (assembly a))
    (hE:E=∑' a,D a) :
    ‖E‖≤(1+v)^(12*k) := by
  have hv0:0<v:=by linarith
  apply compact_euler_majorant k v E D (tupleTotientMajorant k v⁻¹) assembly hv hD
    (tupleTotientMajorant_summable k (inv_pos.mpr hv0)) (tupleTotientMajorant_nonneg _ _) hInj hLocal hE
  rw [tupleTotientMajorant_tsum_eq k (inv_pos.mpr hv0)]
  exact pow_le_pow_left₀ (tsum_nonneg (pairTotientMajorant_nonneg _)) (pairTotientMajorant_tsum_bound hv0) k
#print axioms tupleTotientMajorant_tsum_eq
#print axioms compact_actual_tuple_euler_bound
end
end Erdos287.CompactPole
