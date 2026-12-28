import SparseHighSmoothReserve
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Every initially feasible high test admits a positive-width
mass interval near the full harmonic mass, uniformly with a
one-term approximation error. -/
theorem eventual_sparse_high_mass_interval (C:ℕ) (hC:0<C):
    ∃ ρ:ℚ,0<ρ ∧ ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→a≤M→M≤C*(M-a)→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)∧
        ∀ z:ℚ,(∑ d∈A,(1:ℚ)/d)-ρ≤z→z≤(∑ d∈A,(1:ℚ)/d)→
          ∃ S⊆A,compactGapSafe S a M∧
            (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
            0≤(∑ d∈S,(1:ℚ)/d)-z∧(∑ d∈S,(1:ℚ)/d)-z≤1/(a:ℚ) := by
  obtain ⟨ρ,hρ,h⟩:=eventual_sparse_high_smooth_reserve C hC
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with n hn
  intro M B a hM ha haM hwidth hB hBsq hBlo hlog hsep hex
  obtain ⟨A,P,hA,hg,hpass,hP,hprops,hbudget⟩:=hn M B a hM ha haM hwidth hB hBsq hBlo hlog hsep hex
  refine ⟨A,hA,hg,hpass,?_⟩
  intro z hlo hhi
  apply sparse_safe_reserve_mass_bracket P A M B a z hB ha hM hA hg hP (fun d hd=>(hprops d hd).1) (fun d hd=>(hprops d hd).2) hpass hhi
  apply (le_div_iff₀ (by exact_mod_cast hM)).2
  nlinarith only [hbudget,mul_le_mul_of_nonneg_right (show (∑ d∈A,(1:ℚ)/d)-z≤ρ by linarith) (show 0≤(M:ℚ) by positivity)]
#print axioms eventual_sparse_high_mass_interval
end Erdos287
