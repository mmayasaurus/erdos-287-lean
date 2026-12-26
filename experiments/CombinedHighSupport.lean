import ProperPowerHeightBudget
import ActualHighFourierFamily
open scoped BigOperators
namespace Erdos287
/-- Combine the tall Fourier bound with full short and proper-power
    support budgets. The sets J may count either peeled sign. -/
theorem combined_high_support
    (T S P:Finset ℕ) (J:ℕ→Finset ℕ) (M A B H:ℕ)
    (Q W:ℝ) (hQ:0<Q)
    (ht:Q*(∑ p∈T,((J p).card:ℝ))≤M)
    (hs:∑ p∈S,((M/p:ℕ):ℝ)≤W)
    (hp:∑ p∈P,M/p≤A*B*H)
    (hS:∀ p∈S,(J p).card≤M/p)
    (hP:∀ p∈P,(J p).card≤M/p) :
    (∑ p∈T,((J p).card:ℝ))+(∑ p∈S,((J p).card:ℝ))+
      (∑ p∈P,((J p).card:ℝ))≤(M:ℝ)/Q+W+(A:ℝ)*B*H := by
  have ht' : (∑ p∈T,((J p).card:ℝ))≤(M:ℝ)/Q := by
    apply (le_div_iff₀ hQ).2
    linarith
  have hs' : (∑ p∈S,((J p).card:ℝ))≤W :=
    (Finset.sum_le_sum (fun p hp=>by exact_mod_cast hS p hp)).trans hs
  have hp' : (∑ p∈P,((J p).card:ℝ))≤(A:ℝ)*B*H := by
    have hh := (Finset.sum_le_sum hP).trans hp
    exact_mod_cast hh
  linarith
#print axioms combined_high_support
end Erdos287
