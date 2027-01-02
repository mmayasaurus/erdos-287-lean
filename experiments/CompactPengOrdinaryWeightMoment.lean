import CompactPengCommonCount
import CompactPengLogMomentSandwich
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactOrdinaryPrimeCount {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ):ℝ:=
  ∑ r∈Finset.Ioc L R,if W∣r∧(a i*r+1).Prime then compactSieveSquare a lam r else 0
theorem compact_log_count_sandwich {k D:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (N:ℝ) (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N)
    (ha:0<a i) (haD:a i≤D) (hNL:N≤L) (hR:(R:ℝ)≤40*N):
    Real.log N*compactOrdinaryPrimeCount a W L R i lam≤compactLogPrimeCount a W L R i lam ∧
    compactLogPrimeCount a W L R i lam≤(1+1/100000000:ℝ)*Real.log N*compactOrdinaryPrimeCount a W L R i lam:=by
  unfold compactOrdinaryPrimeCount compactLogPrimeCount
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro r hr
    have hrN:N≤r:=hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le)
    have hrR:(r:ℝ)≤40*N:=(show (r:ℝ)≤R by exact_mod_cast (Finset.mem_Ioc.mp hr).2).trans hR
    have hh:=compact_peng_affine_log_sandwich k D (a i) r N hk hD hDb hscale ha haD hrN hrR
    push_cast at hh
    split_ifs
    · exact mul_le_mul_of_nonneg_right hh.1 (sq_nonneg _)
    · simp
  · apply Finset.sum_le_sum
    intro r hr
    have hrN:N≤r:=hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le)
    have hrR:(r:ℝ)≤40*N:=(show (r:ℝ)≤R by exact_mod_cast (Finset.mem_Ioc.mp hr).2).trans hR
    have hh:=compact_peng_affine_log_sandwich k D (a i) r N hk hD hDb hscale ha haD hrN hrR
    push_cast at hh
    split_ifs
    · exact mul_le_mul_of_nonneg_right hh.2 (sq_nonneg _)
    · simp
#print axioms compact_log_count_sandwich
end
end Erdos287.CompactPole
