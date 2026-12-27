import Mathlib.Tactic
namespace Erdos287

/-- The two neighbors of an odd site are even, with exactly one
divisible by four. This constrains the possible branches in any
harmonic contact graph whose two even sites share their valuation. -/
theorem odd_two_neighbors_color (a b c : ℕ)
    (ha:Odd a) (hb:b+1=a∨a+1=b) (hc:c+1=a∨a+1=c) (hne:b≠c) :
    (4∣b ∧ ¬4∣c) ∨ (4∣c ∧ ¬4∣b) := by
  have hodd:=Nat.odd_iff.mp ha
  have hbm : b%4<4 := Nat.mod_lt _ (by decide)
  have hcm : c%4<4 := Nat.mod_lt _ (by decide)
  simp only [Nat.dvd_iff_mod_eq_zero]
  rcases hb with h|h <;> rcases hc with h'|h' <;> omega

/-- At a shared odd contact, neighboring blocks cannot have the
same dyadic color if their chosen even sites are distinct and the
color truth agrees with their companion site. -/
theorem different_contact_block_colors (a b c B C : ℕ)
    (ha:Odd a) (hb:b+1=a∨a+1=b) (hc:c+1=a∨a+1=c) (hne:b≠c)
    (hB:(4∣b)↔4∣B) (hC:(4∣c)↔4∣C) :
    (4∣B ∧ ¬4∣C) ∨ (4∣C ∧ ¬4∣B) := by
  have hh:=odd_two_neighbors_color a b c ha hb hc hne
  simpa only [hB,hC] using hh

#print axioms odd_two_neighbors_color
#print axioms different_contact_block_colors
end Erdos287
