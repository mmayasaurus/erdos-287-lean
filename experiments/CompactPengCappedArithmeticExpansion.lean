-- Finite expansion adapted from Peng, SieveWeights/Weights.lean and SinglePrimeMoment/SmallJointArithmetic.lean.
import CompactPengCappedDensityTotient
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactSieveSquare {k:ℕ} (a:Fin k→ℕ) (lam:(Fin k→ℕ)→₀ℝ) (r:ℕ):ℝ:=
    (∑ d∈lam.support,if ∀ i,d i∣a i*r+1 then lam d else 0)^2

def compactPrimePairCount {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (d f:Fin k→ℕ):ℝ:=
  ∑ r∈Finset.Ioc L R,if W∣r ∧ (∀ j,Nat.lcm (d j) (f j)∣a j*r+1) ∧ (a i*r+1).Prime then
    Real.log (a i*r+1) else 0

def compactLogPrimeCount {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ):ℝ:=
  ∑ r∈Finset.Ioc L R,if W∣r ∧ (a i*r+1).Prime then
    Real.log (a i*r+1)*compactSieveSquare a lam r else 0

theorem compact_log_prime_count_expansion {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ):
    compactLogPrimeCount a W L R i lam=
      ∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimePairCount a W L R i d f:=by
  classical
  unfold compactLogPrimeCount compactSieveSquare compactPrimePairCount
  simp_rw [Finset.mul_sum,Finset.sum_comm (s:=lam.support) (t:=Finset.Ioc L R)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [pow_two,Finset.sum_mul_sum]
  by_cases h:W∣r ∧ (a i*r+1).Prime
  · rw [if_pos h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    have hiff:(∀ j,Nat.lcm (d j) (f j)∣a j*r+1)↔(∀ j,d j∣a j*r+1)∧(∀ j,f j∣a j*r+1):=by
      constructor
      · intro h; exact ⟨fun j=>(Nat.dvd_lcm_left _ _).trans (h j),fun j=>(Nat.dvd_lcm_right _ _).trans (h j)⟩
      · intro h j;exact Nat.lcm_dvd (h.1 j) (h.2 j)
    simp only [show (W∣r ∧ (∀ j,Nat.lcm (d j) (f j)∣a j*r+1) ∧ (a i*r+1).Prime)↔
        ((∀ j,d j∣a j*r+1)∧(∀ j,f j∣a j*r+1)) by tauto]
    by_cases hD:∀ j,d j∣a j*r+1 <;> by_cases hF:∀ j,f j∣a j*r+1 <;> simp [hD,hF] <;> ring
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro f hf
    have hn:¬(W∣r ∧ (∀ j,Nat.lcm (d j) (f j)∣a j*r+1) ∧ (a i*r+1).Prime):=by tauto
    simp [hn]

/-- A pointwise progression estimate for all supported pairs gives the
weighted count estimate with the actual squared coefficient mass. -/
theorem compact_log_prime_count_error {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ) (ρ:(Fin k→ℕ)→(Fin k→ℕ)→ℝ) (E:ℝ)
    (hE:∀ d∈lam.support,∀ f∈lam.support,|compactPrimePairCount a W L R i d f-((R:ℝ)-L)*ρ d f|≤E):
    |compactLogPrimeCount a W L R i lam-((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*ρ d f)|≤
      E*(∑ d∈lam.support,|lam d|)^2:=by
  rw [compact_log_prime_count_expansion]
  have he:(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimePairCount a W L R i d f)-
    ((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*ρ d f)=
      ∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*(compactPrimePairCount a W L R i d f-((R:ℝ)-L)*ρ d f):=by
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    ring
  rw [he]
  exact compact_weighted_double_error_le lam.support lam _ hE
#print axioms compact_log_prime_count_expansion
#print axioms compact_log_prime_count_error
end
end Erdos287.CompactPole
