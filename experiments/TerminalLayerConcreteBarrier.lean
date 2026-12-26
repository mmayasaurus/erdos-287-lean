import TerminalDigitBudget
open scoped BigOperators
namespace Erdos287

/-- Concrete nonempty terminal pool exactly at P=11 with a=10000.
LCM(11)=27720, p-free part2520, so the complementary weights are
at most two. The layer may contain eligible denominators, but
even the entire pool misses some residue. -/
theorem terminal11_nonempty_but_incomplete (C:Finset ℕ)
    (hC:∀ c∈C,0<c ∧ c∣2520 ∧ 10000≤11*c) :
    ∃ r:ZMod 11,∀ S⊆C,(∑ c∈S,(c:ZMod 11)⁻¹)≠r := by
  letI : Fact (Nat.Prime 11):=⟨by decide⟩
  exact terminal_residue_budget_barrier 11 1 10000 2520 (by decide) (by decide) (by decide)
    C (by simpa using hC) (by decide +kernel)

/-- Eligibility is not empty in this example; the insufficiency
is genuinely due to the finite numerator budget. -/
theorem terminal11_eligible : 11*2520∣Nat.lcmUpto 11 ∧ 10000≤11*2520 := by decide +kernel
#print axioms terminal11_nonempty_but_incomplete
#print axioms terminal11_eligible
end Erdos287
