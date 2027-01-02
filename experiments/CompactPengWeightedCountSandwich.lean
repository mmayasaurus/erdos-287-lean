import CompactPengConcreteCountError
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactUnweightedPrimeCount {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ):ℝ:=
  ∑ r∈Ioc L R,if W∣r∧(a i*r+1).Prime then compactSieveSquare a lam r else 0

theorem compact_log_count_sandwich {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ)
    (α β:ℝ)
    (hlog:∀ r∈Ioc L R,α≤Real.log (a i*r+1:ℕ)∧Real.log (a i*r+1:ℕ)≤β):
    α*compactUnweightedPrimeCount a W L R i lam≤compactLogPrimeCount a W L R i lam ∧
    compactLogPrimeCount a W L R i lam≤β*compactUnweightedPrimeCount a W L R i lam:=by
  unfold compactUnweightedPrimeCount compactLogPrimeCount
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro r hr
  · have hw:0≤compactSieveSquare a lam r:=by unfold compactSieveSquare;positivity
    by_cases h:W∣r∧(a i*r+1).Prime
    · simp [h]; exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using (hlog r hr).1) hw
    · simp [h]
  · have hw:0≤compactSieveSquare a lam r:=by unfold compactSieveSquare;positivity
    by_cases h:W∣r∧(a i*r+1).Prime
    · simp [h]; exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using (hlog r hr).2) hw
    · simp [h]

/-- A normalized log-weighted count close to a positive reference yields
a quantitative positive unweighted count. -/
theorem compact_normalized_unweighted_positive (S T I Z L v ε η:ℝ)
    (hZ:0<Z) (hI:0<I) (hL:0<L) (hv:0<v)
    (hε:0≤ε) (hε1:ε<1) (hη:0≤η)
    (hmain:|Z*T-L*I|≤ε*L*I)
    (hS:v*S≤T∧T≤(1+η)*v*S) :
    (1-ε)*L*I/(Z*(1+η)*v)≤S ∧ S≤(1+ε)*L*I/(Z*v) ∧ 0<S:=by
  have hS1:=mul_le_mul_of_nonneg_left hS.1 hZ.le
  have hS2:=mul_le_mul_of_nonneg_left hS.2 hZ.le
  have hlo: (1-ε)*L*I≤Z*T:=by nlinarith only [(abs_le.mp hmain).1]
  have hhi: Z*T≤(1+ε)*L*I:=by nlinarith only [(abs_le.mp hmain).2]
  have hdiv:0<Z*(1+η)*v:=by positivity
  have hZV:0<Z*v:=by positivity
  have hleft: (1-ε)*L*I/(Z*(1+η)*v)≤S:=by
    apply (div_le_iff₀ hdiv).2
    nlinarith only [hlo,hS2]
  have hright:S≤(1+ε)*L*I/(Z*v):=by
    apply (le_div_iff₀ hZV).2
    nlinarith only [hhi,hS1]
  refine ⟨hleft,hright,?_⟩
  exact (by positivity:0<(1-ε)*L*I/(Z*(1+η)*v)).trans_le hleft
#print axioms compact_log_count_sandwich
#print axioms compact_normalized_unweighted_positive
end
end Erdos287.CompactPole
