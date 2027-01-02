import CompactPengDecorationMajorant
import Mathlib.Tactic
open Set Filter
open scoped Topology
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
section

variable {ι M : Type*} [DecidableEq ι] [Zero M]

def extendState (P : Finset ι) (v : P → M) : ι →₀ M :=
  Finsupp.onFinset P (fun i ↦ if hi : i ∈ P then v ⟨i, hi⟩ else 0)
    (fun i hi ↦ by by_contra h; exact hi (by simp [h]))

@[simp] theorem extendState_apply_mem (P : Finset ι) (v : P → M) (i : P) :
    extendState P v i = v i := by simp [extendState]

theorem extendState_injective (P : Finset ι) : Function.Injective (extendState (M := M) P) := by
  intro v u h
  funext i
  simpa only [extendState_apply_mem] using congrArg (fun a : ι →₀ M ↦ a i) h

variable [Fintype M] [DecidableEq M]

def stateBox (P : Finset ι) : Finset (ι →₀ M) :=
  Finset.univ.map ⟨extendState P, extendState_injective P⟩

theorem mem_stateBox (P : Finset ι) (a : ι →₀ M) : a ∈ stateBox P ↔ a.support ⊆ P := by
  constructor
  · intro ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ha
    intro i hi
    by_contra hp
    have hne := Finsupp.mem_support_iff.mp hi
    exact hne (by simp [extendState, hp])
  · intro ha
    apply Finset.mem_map.mpr
    refine ⟨fun i : P ↦ a i, Finset.mem_univ _, ?_⟩
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ P
    · simp [extendState, hi]
    · have hzero : a i = 0 := by
        by_contra hne
        exact hi (ha (Finsupp.mem_support_iff.mpr hne))
      simp [extendState, hi, hzero]

theorem stateBox_tendsto : Tendsto (stateBox (ι := ι) (M := M)) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  refine eventually_atTop.2 ⟨S.biUnion Finsupp.support, ?_⟩
  intro P hP a ha
  apply (mem_stateBox P a).mpr
  exact (Finset.subset_biUnion_of_mem Finsupp.support ha).trans hP

theorem sum_stateBox (w : ι → M → ℂ) (hw : ∀ i, w i 0 = 1) (P : Finset ι) :
    (∑ a ∈ stateBox P, decorationProduct w a) = ∏ i ∈ P, ∑ m : M, w i m := by
  rw [stateBox, Finset.sum_map]
  have hprod : ∀ v : P → M, decorationProduct w (extendState P v) = ∏ i : P, w i (v i) := by
    intro v
    have hsub : (extendState P v).support ⊆ P := (mem_stateBox P _).mp
      (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    calc
      decorationProduct w (extendState P v) = ∏ i ∈ P, w i (extendState P v i) := by
        apply Finset.prod_subset_one_on_sdiff hsub
        · intro i hi
          have hz : extendState P v i = 0 := by
            simpa only [Finsupp.mem_support_iff, not_not] using (Finset.mem_sdiff.mp hi).2
          rw [hz, hw]
        · intro _ _
          rfl
      _ = ∏ i : P, w i (v i) := by
        rw [← Finset.prod_attach]
        apply Finset.prod_congr rfl
        intro i _
        rw [extendState_apply_mem]
  change (∑ v : P → M, decorationProduct w (extendState P v)) = _
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  exact Finset.prod_attach P (fun i ↦ ∑ m : M, w i m)

theorem hasProd_state_sums (w : ι → M → ℂ) (hw : ∀ i, w i 0 = 1)
    (hs : Summable (decorationProduct w)) :
    HasProd (fun i ↦ ∑ m : M, w i m) (∑' a : ι →₀ M, decorationProduct w a) := by
  have ht := hs.hasSum.comp (stateBox_tendsto (ι := ι) (M := M))
  change Tendsto (fun P : Finset ι ↦ ∏ i ∈ P, ∑ m : M, w i m) atTop _
  apply ht.congr'
  exact Eventually.of_forall (sum_stateBox w hw)

end

def stateAllowed {k : ℕ} (i : Fin k) : PrimeState k → Prop
  | .absent => True
  | .left j => j ≠ i
  | .right j => j ≠ i
  | .both j => j ≠ i

def primeStateWeight {k : ℕ} (N : ℝ) (i : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) : ℂ :=
  match v with
  | .absent => 1
  | _ => if stateAllowed i v then stateNumerator N p v s t / ((p : ℂ) - 1) else 0

def twoMarkedStateWeight {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) : ℂ := if stateAllowed j v then primeStateWeight N i p v s t else 0

def twoMarkedPrimeFactor {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ) (s t : Fin k → ℝ) : ℂ :=
  ∑ v : PrimeState k, twoMarkedStateWeight N i j p v s t

theorem primeStateWeight_norm_le_totient {k : ℕ} (N : ℝ) (i : Fin k) (p : ℕ)
    (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖primeStateWeight N i p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  cases v <;> simp only [primeStateWeight, totientStateWeight]
  · exact le_rfl
  all_goals split_ifs <;> first | exact le_rfl | simpa only [norm_zero] using norm_nonneg (_ : ℂ)

theorem twoMarkedStateWeight_norm_le_totient {k : ℕ} (N : ℝ) (i j : Fin k) (p : ℕ)
    (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖twoMarkedStateWeight N i j p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  unfold twoMarkedStateWeight
  split_ifs
  · exact primeStateWeight_norm_le_totient N i p v s t
  · simpa only [norm_zero] using norm_nonneg (totientStateWeight N p v s t)

def markedCappedStateWeight {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ) (v : PrimeState k)
    (s t : Fin k → ℝ) : ℂ :=
  if p ≤ y then primeStateWeight N i p v s t else twoMarkedStateWeight N i j p v s t

theorem markedCappedStateWeight_zero {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ) (s t : Fin k → ℝ) :
    markedCappedStateWeight N y i j p 0 s t = 1 := by
  change markedCappedStateWeight N y i j p .absent s t = 1
  simp [markedCappedStateWeight, twoMarkedStateWeight, stateAllowed, primeStateWeight]

theorem markedCappedStateWeight_norm_le {k : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k) (p : ℕ)
    (v : PrimeState k) (s t : Fin k → ℝ) :
    ‖markedCappedStateWeight N y i j p v s t‖ ≤ ‖totientStateWeight N p v s t‖ := by
  unfold markedCappedStateWeight
  split_ifs
  · exact primeStateWeight_norm_le_totient N i p v s t
  · exact twoMarkedStateWeight_norm_le_totient N i j p v s t

theorem markedCapped_products_norm_le {k W : ℕ} (N : ℝ) (y : ℕ) (i j : Fin k)
    (a : PrimeDecoration k W) (s t : Fin k → ℝ) :
    ‖decorationProduct (fun (p : OutsidePrime W) v ↦ markedCappedStateWeight N y i j p v s t) a‖ ≤
      ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖ := by
  simp only [decorationProduct, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ markedCappedStateWeight_norm_le N y i j p (a p) s t)

theorem markedCapped_products_summable {k W : ℕ} {N : ℝ} (hN : 1 < N)
    (y : ℕ) (i j : Fin k) (s t : Fin k → ℝ) :
    Summable (fun a : PrimeDecoration k W ↦
      decorationProduct (fun (p : OutsidePrime W) v ↦ markedCappedStateWeight N y i j p v s t) a) := by
  exact ((totientStateWeight_products_summable (W := W) hN s t).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun a ↦ markedCapped_products_norm_le N y i j a s t)).of_norm


/-- The genuine capped Euler product (sum of the allowed prime states)
satisfies the generic dimension envelope. -/
theorem compact_actual_capped_euler_bound {k W:ℕ} {N:ℝ} (hN:1<N) (hv:1≤Real.log N)
    (y:ℕ) (i j:Fin k) (s t:Fin k→ℝ) :
    ‖∏' p:OutsidePrime W, ∑ v:PrimeState k, markedCappedStateWeight N y i j p v s t‖≤
      (1+Real.log N)^(12*k) := by
  let w:=fun (p:OutsidePrime W) v=>markedCappedStateWeight N y i j p v s t
  have hs:Summable (decorationProduct w):=markedCapped_products_summable hN y i j s t
  have hp:=hasProd_state_sums w (fun p=>markedCappedStateWeight_zero N y i j p s t) hs
  rw [hp.tprod_eq]
  apply compact_actual_tuple_euler_bound k (Real.log N) _ (decorationProduct w) assemble hv hs.norm assemble_injective _ rfl
  intro a
  exact (markedCapped_products_norm_le N y i j a s t).trans (totientStateWeight_products_norm_le hN a s t)
#print axioms hasProd_state_sums
#print axioms compact_actual_capped_euler_bound
end
end Erdos287.CompactPole
