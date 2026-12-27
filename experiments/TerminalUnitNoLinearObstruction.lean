import TerminalStepUnitUnconditional
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- An unrestricted terminal row with unit difference gcd cannot
be excluded by any congruence shared by all of its normalized masses,
unless the modulus itself is one. -/
theorem unit_step_no_common_modulus (m:Finset ℤ) (r z:ℤ) (q:ℕ)
    (hr:r∈m) (hunit:integerDifferenceStep m r=1)
    (h:∀ x∈m,(q:ℤ)∣x-z) : q=1 := by
  have hd:q∣integerDifferenceStep m r:=by
    unfold integerDifferenceStep
    apply Finset.dvd_gcd
    intro x hx
    apply Int.natCast_dvd.mp
    have hh:=dvd_sub (h x hx) (h r hr)
    have he:(x-z)-(r-z)=x-r:=by ring
    rwa [he] at hh
  rw [hunit] at hd
  exact Nat.dvd_one.mp hd

theorem eventually_terminal_no_common_modulus (t:ℕ) (ht:0<t):
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→
      ∀ a:ℕ,0<a→2*a≤H+1→
      ∀ q:ℕ,∀ z:ℤ,
      (∀ x∈normalizedNumeratorMenu (Finset.Icc a H) (fun j=>(((Finset.Icc a H).lcm id)/j:ℕ)) 0 p,
        (q:ℤ)∣x-z)→q=1 := by
  filter_upwards [eventually_terminal_integer_unit t ht] with k h
  intro M B hM hB p H hp hpM hpH hk a ha hh q z hq
  let J:=Finset.Icc a H
  let m:=normalizedNumeratorMenu J (fun j=>((J.lcm id)/j:ℕ)) 0 p
  have hzero:(0:ℤ)∈m:=normalized_menu_mem J ∅ (fun j=>(((J.lcm id)/j:ℕ):ℤ)) 0 p 0
    (by exact_mod_cast hp.ne_zero) (Finset.empty_subset _) (by simp)
  exact unit_step_no_common_modulus m 0 z q hzero (h M B hM hB p H hp hpM hpH hk a ha hh) hq
#print axioms unit_step_no_common_modulus
#print axioms eventually_terminal_no_common_modulus
end Erdos287
