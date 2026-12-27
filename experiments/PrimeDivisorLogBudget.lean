import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Counting only distinct large prime divisors is stronger than
counting all divisors in Croot's inverse-residue progression test. -/
theorem prime_divisor_log_budget (J:Finset ℕ) (L n:ℕ)
    (hL:1<L) (hn:0<n)
    (h:∀ j∈J,j.Prime ∧ L≤j ∧ j∣n) :
    (J.card:ℝ)*Real.log L≤Real.log n := by
  classical
  have hs:J⊆n.primeFactors:=by
    intro j hj
    exact Nat.mem_primeFactors.mpr ⟨(h j hj).1,(h j hj).2.2,hn.ne'⟩
  have hd: (∏ j∈J,j)∣n := by
    exact (Finset.prod_dvd_prod_of_subset J n.primeFactors id hs).trans (Nat.prod_primeFactors_dvd n)
  have hp:L^J.card≤∏ j∈J,j := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun j hj=>(h j hj).2.1)
  have hc:L^J.card≤n := hp.trans (Nat.le_of_dvd hn hd)
  have hlog:=Real.strictMonoOn_log.monotoneOn
    (show (L:ℝ)^J.card∈Set.Ioi 0 by change (0:ℝ)<(L:ℝ)^J.card; positivity)
    (show (n:ℝ)∈Set.Ioi 0 by change (0:ℝ)<n; exact_mod_cast hn)
    (by exact_mod_cast hc : (L:ℝ)^J.card≤n)
  rw [Real.log_pow] at hlog
  exact hlog

#print axioms prime_divisor_log_budget
end Erdos287
