import CompactPengSinglePoleMoment
import CompactPengZeroEulerBounds
import CompactPengMarkedLocal
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.BFMCoefficients
set_option maxHeartbeats 1500000
theorem compact_same_mark_state {k:ℕ} (N:ℝ) (y:ℕ) (i:Fin k) (p:ℕ) (v:PrimeState k) (s t:Fin k→ℝ):
    markedCappedStateWeight N y i i p v s t=primeStateWeight N i p v s t:=by
  unfold markedCappedStateWeight
  split_ifs
  · rfl
  · unfold twoMarkedStateWeight
    split_ifs with h
    · rfl
    · cases v <;> simp_all [stateAllowed,primeStateWeight]

theorem compact_same_mark_factor {k:ℕ} (N:ℝ) (y:ℕ) (i:Fin k) (p:ℕ) (s t:Fin k→ℝ):
    markedCappedPrimeFactor N y i i p s t=markedPrimeFactor N i p s t:=by
  rw [←markedCappedStateWeight_sum]
  unfold markedPrimeFactor
  simp_rw [compact_same_mark_state]

def compactSingleEuler {k U D:ℕ} (N:ℝ) (i:Fin k) (s t:Fin k→ℝ):ℂ:=
    ∏' p:OutsidePrime (preSieveModulus U D),markedPrimeFactor N i p s t

theorem compact_single_euler_eq {k n U D:ℕ} (e:(Fin 1⊕Fin n)≃Fin k) (N:ℝ) (s t:Fin k→ℝ):
    compactSingleEuler (U:=U) (D:=D) N (e (.inl 0)) s t=
    ∏' p:OutsidePrime (preSieveModulus U D),primeLocalFactor p ((p:ℝ)-1)
       (fun j=>mellinShift N (s (e (.inr j)))) (fun j=>mellinShift N (t (e (.inr j)))):=by
  unfold compactSingleEuler
  apply tprod_congr
  intro p
  exact markedPrimeFactor_eq_localFactor p.property.1 N e s t

theorem compact_single_euler_bound {k U D:ℕ} {N:ℝ} (hN:1<N) (hv:1≤Real.log N)
    (i:Fin k) (s t:Fin k→ℝ):
    ‖compactSingleEuler (U:=U) (D:=D) N i s t‖≤(1+Real.log N)^(12*k):=by
  have h:=compact_actual_capped_euler_bound (W:=preSieveModulus U D) hN hv 0 i i s t
  simpa only [markedCappedStateWeight_sum,compact_same_mark_factor,compactSingleEuler] using h
theorem compact_single_euler_measurable {k U D:ℕ} {N:ℝ} (hN:1<N) (i:Fin k):
    Measurable (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>compactSingleEuler (U:=U) (D:=D) N i z.1 z.2):=by
  have h:=compact_capped_euler_measurable (W:=preSieveModulus U D) hN 0 i i
  simpa only [markedCappedStateWeight_sum,compact_same_mark_factor,compactSingleEuler] using h
#print axioms compact_same_mark_state
#print axioms compact_single_euler_eq
#print axioms compact_single_euler_bound
#print axioms compact_single_euler_measurable
end
end Erdos287.CompactPole
