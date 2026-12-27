import PrimePoolCollisionCount
import TerminalCompositeUnit
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- Full eventual unit integer step for an unrestricted ordinary
terminal prime row. No prime-pool count or composite coverage
hypothesis remains. The dyadic height restriction explicitly fixes
a polynomial scale, and the interval begins in the lower half. -/
theorem eventually_terminal_integer_unit (t:ℕ) (ht:0<t):
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→
      ∀ a:ℕ,0<a→2*a≤H+1→
      integerDifferenceStep (normalizedNumeratorMenu (Finset.Icc a H)
        (fun j=>(((Finset.Icc a H).lcm id)/j:ℕ)) 0 p) 0=1 := by
  let d:=4*t
  have he:∀ᶠ k:ℕ in atTop, max 343 (32*d)≤2^k:=by
    have hp:Tendsto (fun k:ℕ=>(2:ℝ)^k) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hh:=hp.eventually_ge_atTop ((max 343 (32*d):ℕ):ℝ)
    filter_upwards [hh] with k hk
    exact_mod_cast hk
  filter_upwards [eventually_terminal_unit_given_prime_count t d ht,
    eventually_prime_pool_collision_count t ht,he] with k hunit hcount hk
  intro M B hM hB p H hp hpM hpH hkH a ha hh
  have hlarge:=hk.trans hkH
  have h343:343≤H:=(le_max_left _ _).trans hlarge
  have hdH:32*d≤H:=(le_max_right _ _).trans hlarge
  apply hunit M B hM hB p H hp hpM hpH hkH h343 hdH a ha hh (halfPrimePool H)
    (halfPrimePool_subset a H hh) (halfPrimePool_prime H)
  exact hpM.trans_lt (hcount M B H hM hB hkH)
#print axioms eventually_terminal_integer_unit
end Erdos287
