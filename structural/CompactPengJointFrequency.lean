import CompactPengJointWeight
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin Erdos287.BFMCoefficients Erdos287.SinglePrimeMoment
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def compactExpandedFrequency {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (s : Fin k → ℝ) (u : ℝ) (i : Fin k) : ℝ :=
  Sum.elim (fun j : Fin 2 ↦ if j = 0 then 0 else u)
    (fun r : Fin n ↦ s (e (.inr r))) (e.symm i)

@[simp] theorem compactExpandedFrequency_retained {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (s : Fin k → ℝ) (u : ℝ) (r : Fin n) :
    compactExpandedFrequency e s u (e (.inr r)) = s (e (.inr r)) := by
  simp [compactExpandedFrequency]

theorem compactExpandedFrequency_low {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    {H : ℝ} (hH : 0 ≤ H) (s : Fin k → ℝ) (u : ℝ)
    (hs : ∀ i, |s i| ≤ H) (hu : |u| ≤ H) :
    ∀ i, |compactExpandedFrequency e s u i| ≤ H := by
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  cases x with
  | inl j =>
    fin_cases j <;> simp [compactExpandedFrequency, hH, hu]
  | inr r => simpa using hs (e (.inr r))

theorem compactExpandedFrequency_continuous {k n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k) :
    Continuous (fun z : (Fin k → ℝ) × ℝ ↦ compactExpandedFrequency e z.1 z.2) := by
  apply continuous_pi
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  cases x with
  | inl j => fin_cases j <;> simp [compactExpandedFrequency] <;> fun_prop
  | inr r => simp [compactExpandedFrequency]; fun_prop

theorem compactAugLow_frequency {k : ℕ} {H : ℝ} {z : CompactAugCoord k}
    (hz : z ∉ compactAugHighFrequency k H) :
    (∀ i, |z.1.1 i| ≤ H) ∧ (∀ i, |z.1.2 i| ≤ H) ∧ |z.2.1| ≤ H ∧ |z.2.2| ≤ H := by
  classical
  change ¬ ((∃ i, H < |z.1.1 i| ∨ H < |z.1.2 i|) ∨ H < |z.2.1| ∨ H < |z.2.2|) at hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i; exact le_of_not_gt (fun hi ↦ hz (Or.inl ⟨i,Or.inl hi⟩))
  · intro i; exact le_of_not_gt (fun hi ↦ hz (Or.inl ⟨i,Or.inr hi⟩))
  · exact le_of_not_gt (fun hi ↦ hz (Or.inr (Or.inl hi)))
  · exact le_of_not_gt (fun hi ↦ hz (Or.inr (Or.inr hi)))

#print axioms compactExpandedFrequency_low
#print axioms compactExpandedFrequency_continuous
#print axioms compactAugLow_frequency
end
end Erdos287.CompactPole
