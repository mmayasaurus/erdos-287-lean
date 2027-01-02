import CompactPengMarkedModels
import CompactPengActualLowFrequency
import Mathlib.Tactic
open Erdos287.BFMCoefficients Erdos287.EulerFactors Erdos287.ZeroMomentMellin
namespace Erdos287.CompactPole
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
theorem mellinExponential_log_eq_cpow {d : ℕ} (hd : 0 < d) (N s : ℝ) :
    mellinExponential (Real.log d / Real.log N) s = (d : ℂ) ^ (-mellinShift N s) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlog : Complex.log (d : ℂ) = (Real.log (d : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg d)).symm
  rw [Complex.cpow_def_of_ne_zero hdC, hlog]
  unfold mellinExponential mellinShift
  congr 1
  push_cast
  simp only [div_eq_mul_inv]
  ring

def coordinateDirichletTerm (N : ℝ) (d e : ℕ) (s s' : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℂ) * mellinExponential (Real.log d / Real.log N) s) *
    ((ArithmeticFunction.moebius e : ℂ) * mellinExponential (Real.log e / Real.log N) s') /
      (Nat.lcm d e : ℂ)
def coordinatePrimeContribution (N : ℝ) (p : ℕ) (s s' : ℝ) : ℂ :=
  coordinateDirichletTerm N p 1 s s' + coordinateDirichletTerm N 1 p s s' +
    coordinateDirichletTerm N p p s s'

def primeDirichletFactor (k : ℕ) (N : ℝ) (p : ℕ) (s s' : Fin k → ℝ) : ℂ :=
  1 + ∑ i, coordinatePrimeContribution N p (s i) (s' i)

theorem coordinatePrimeContribution_eq {p : ℕ} (hp : p.Prime) (N s s' : ℝ) :
    coordinatePrimeContribution N p s s' =
      -((p : ℂ) ^ (-mellinShift N s) + (p : ℂ) ^ (-mellinShift N s') -
        (p : ℂ) ^ (-(mellinShift N s + mellinShift N s'))) / p := by
  have h1 : ∀ u : ℝ, mellinExponential (Real.log (1 : ℕ) / Real.log N) u = 1 := by
    intro u
    simp [mellinExponential]
  unfold coordinatePrimeContribution coordinateDirichletTerm
  simp only [ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
    Int.cast_neg, Int.cast_one, Nat.lcm_one_right, Nat.lcm_one_left, Nat.lcm_self, h1,
    neg_mul, one_mul, mul_one]
  rw [mellinExponential_log_eq_cpow hp.pos N s,
    mellinExponential_log_eq_cpow hp.pos N s']
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [show -(mellinShift N s + mellinShift N s') =
    -mellinShift N s + -mellinShift N s' by ring, Complex.cpow_add _ _ hpC]
  ring

theorem stateWeight_coordinate_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (s s' : Fin k → ℝ) (i : Fin k) :
    stateWeight N p (PrimeState.left i) s s' + stateWeight N p (PrimeState.right i) s s' +
      stateWeight N p (PrimeState.both i) s s' = coordinatePrimeContribution N p (s i) (s' i) := by
  simp [stateWeight, stateNumerator, oneDivisorFactor, coordinatePrimeContribution, coordinateDirichletTerm,
    ArithmeticFunction.moebius_apply_prime hp, mellinExponential]

def primeStateEquiv (k : ℕ) : PrimeState k ≃ Option (Fin k ⊕ Fin k ⊕ Fin k) where
  toFun
    | .absent => none
    | .left i => some (.inl i)
    | .right i => some (.inr (.inl i))
    | .both i => some (.inr (.inr i))
  invFun
    | none => .absent
    | some (.inl i) => .left i
    | some (.inr (.inl i)) => .right i
    | some (.inr (.inr i)) => .both i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | (i | (i | i)) <;> rfl


def markedPrimeFactor {k:ℕ} (N:ℝ) (i:Fin k) (p:ℕ) (s t:Fin k→ℝ):ℂ:=∑ v:PrimeState k,primeStateWeight N i p v s t
theorem primeStateWeight_coordinate_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i j : Fin k) (s t : Fin k → ℝ) :
    primeStateWeight N i p (.left j) s t + primeStateWeight N i p (.right j) s t +
      primeStateWeight N i p (.both j) s t =
      if j = i then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s j) (t j) := by
  by_cases hji : j = i
  · simp [primeStateWeight, stateAllowed, hji]
  · rw [ite_eq_right hji, ← stateWeight_coordinate_sum hp N s t j]
    simp [primeStateWeight, stateAllowed, hji, stateWeight]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp

theorem markedPrimeFactor_eq_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i : Fin k) (s t : Fin k → ℝ) :
    markedPrimeFactor N i p s t = 1 + ∑ j : Fin k,
      if j = i then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s j) (t j) := by
  unfold markedPrimeFactor
  rw [← (primeStateEquiv k).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  change 1 + (_ + (_ + _)) = _
  simp_rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simpa only [add_assoc] using primeStateWeight_coordinate_sum hp N i j s t

/-- Reindexing deletes exactly the prime-marked coordinate from the Euler local model. -/
theorem markedPrimeFactor_eq_localFactor {k n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (e : (Fin 1 ⊕ Fin n) ≃ Fin k) (s t : Fin k → ℝ) :
    markedPrimeFactor N (e (.inl 0)) p s t =
      EulerFactors.primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s (e (.inr j)))) (fun j ↦ mellinShift N (t (e (.inr j)))) := by
  rw [markedPrimeFactor_eq_sum hp, ← e.sum_comp]
  simp only [Fintype.sum_sum_type]
  have heq : (∑ j : Fin 1, if e (.inl j) = e (.inl 0) then (0 : ℂ) else
      (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s (e (.inl j))) (t (e (.inl j)))) = 0 := by
    simp [Fin.eq_zero]
  rw [heq, zero_add]
  have hneq (j : Fin n) : e (.inr j) ≠ e (.inl 0) := by
    intro h
    have ht := e.injective h
    cases ht
  simp_rw [ite_eq_right (hneq _), coordinatePrimeContribution_eq hp]
  unfold EulerFactors.primeLocalFactor EulerFactors.localFactor EulerFactors.primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [mul_neg, neg_div, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
theorem twoMarkedStateWeight_coordinate_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i j r : Fin k) (s t : Fin k → ℝ) :
    twoMarkedStateWeight N i j p (.left r) s t + twoMarkedStateWeight N i j p (.right r) s t +
      twoMarkedStateWeight N i j p (.both r) s t =
      if r = i ∨ r = j then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s r) (t r) := by
  by_cases hrj : r = j
  · simp [twoMarkedStateWeight, stateAllowed, hrj]
  · have hl : twoMarkedStateWeight N i j p (.left r) s t = primeStateWeight N i p (.left r) s t := by
      unfold twoMarkedStateWeight
      exact ite_eq_left hrj
    have hh : twoMarkedStateWeight N i j p (.right r) s t = primeStateWeight N i p (.right r) s t := by
      unfold twoMarkedStateWeight
      exact ite_eq_left hrj
    have hb : twoMarkedStateWeight N i j p (.both r) s t = primeStateWeight N i p (.both r) s t := by
      unfold twoMarkedStateWeight
      exact ite_eq_left hrj
    rw [hl, hh, hb]
    simpa only [hrj, or_false] using primeStateWeight_coordinate_sum hp N i r s t

theorem twoMarkedPrimeFactor_eq_sum {k : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (i j : Fin k) (s t : Fin k → ℝ) :
    twoMarkedPrimeFactor N i j p s t = 1 + ∑ r : Fin k,
      if r = i ∨ r = j then 0 else (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s r) (t r) := by
  unfold twoMarkedPrimeFactor
  rw [← (primeStateEquiv k).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  rw [show twoMarkedStateWeight N i j p .absent s t = 1 by
    simp [twoMarkedStateWeight, stateAllowed, primeStateWeight]]
  simp_rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simpa only [add_assoc] using twoMarkedStateWeight_coordinate_sum hp N i j r s t

theorem twoMarkedPrimeFactor_eq_localFactor {k n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (s t : Fin k → ℝ) :
    twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t =
      primeLocalFactor p ((p : ℝ) - 1)
        (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r)))) := by
  rw [twoMarkedPrimeFactor_eq_sum hp, ← e.sum_comp]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [true_or, or_true, ite_true, zero_add]
  have hneq (r : Fin n) : ¬(e (.inr r) = e (.inl 0) ∨ e (.inr r) = e (.inl 1)) := by
    rintro (h | h) <;> have ht := e.injective h <;> cases ht
  simp_rw [ite_eq_right (hneq _), coordinatePrimeContribution_eq hp]
  unfold primeLocalFactor localFactor primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [mul_neg, neg_div, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp


def markedCappedPrimeFactor {k:ℕ} (N:ℝ) (y:ℕ) (i j:Fin k) (p:ℕ) (s t:Fin k→ℝ):ℂ:=if p≤y then markedPrimeFactor N i p s t else twoMarkedPrimeFactor N i j p s t

theorem markedCappedStateWeight_sum {k:ℕ} (N:ℝ) (y:ℕ) (i j:Fin k) (p:ℕ) (s t:Fin k→ℝ) : (∑ v:PrimeState k,markedCappedStateWeight N y i j p v s t)=markedCappedPrimeFactor N y i j p s t := by by_cases hp:p≤y <;> simp only [markedCappedStateWeight,markedCappedPrimeFactor,hp,ite_true,ite_false] <;> rfl

#print axioms twoMarkedPrimeFactor_eq_localFactor
end
end Erdos287.CompactPole
