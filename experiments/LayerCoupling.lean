module
public import Std
@[expose] public section
namespace Erdos287

/-- A concrete conflict between two valuation layers of 2 and 3.
The variables are 0/1 selection indicators for the five nonzero sites. -/
theorem coupled_layer_conflict (x8 x9 x12 x15 x16 x18 : Nat)
    (h8 : x8 ≤ 1) (h9 : x9 ≤ 1) (h12 : x12 ≤ 1)
    (h15 : x15 ≤ 1) (h16 : x16 ≤ 1) (h18 : x18 ≤ 1)
    (gap8 : 1 ≤ x8+x9) (gap15 : 1 ≤ x15+x16)
    (h2 : (2*x8+x16)%4=0)
    (h3 : (x9+3*x12+6*x15+5*x18)%9=0) : False := by
  have e8 : x8 = 0 := by omega
  have e16 : x16 = 0 := by omega
  have e9 : x9 = 1 := by omega
  have e15 : x15 = 1 := by omega
  have e18 : x18 = 0 ∨ x18 = 1 := by omega
  have e12 : x12 = 0 ∨ x12 = 1 := by omega
  rcases e18 with e18|e18 <;> rcases e12 with e12|e12 <;>
    simp [e9,e15,e18,e12] at h3

/-- Each prime's two-digit equation can hold together with the other
prime's first digit, while respecting the relevant local gap rules. -/
theorem coupled_layer_independent_witnesses :
    (∃ a b c d e f : Nat, a≤1 ∧ b≤1 ∧ c≤1 ∧ d≤1 ∧ e≤1 ∧ f≤1 ∧
      1≤a+b ∧ 1≤d+e ∧ (2*a+e)%4=0 ∧ (b+3*c+6*d+5*f)%3=0) ∧
    (∃ a b c d e f : Nat, a≤1 ∧ b≤1 ∧ c≤1 ∧ d≤1 ∧ e≤1 ∧ f≤1 ∧
      1≤a+b ∧ 1≤d+e ∧ (2*a+e)%2=0 ∧ (b+3*c+6*d+5*f)%9=0) := by
  constructor
  · exact ⟨0,1,0,1,0,1,by decide⟩
  · exact ⟨1,0,1,1,0,0,by decide⟩

/-- The same impossibility expressed directly in cleared integer weights
for the base interval, without modular inverses. -/
theorem cleared_layer_conflict (x8 x9 x12 x15 x16 x18 : Nat)
    (h8 : x8 ≤ 1) (h9 : x9 ≤ 1) (h12 : x12 ≤ 1)
    (h15 : x15 ≤ 1) (h16 : x16 ≤ 1) (h18 : x18 ≤ 1)
    (gap8 : 1 ≤ x8+x9) (gap15 : 1 ≤ x15+x16)
    (h2 : (2*x8+3*x16)%4=0)
    (h3 : (2*x9+6*x12+3*x15+x18)%9=0) : False := by
  have e8 : x8 = 0 := by omega
  have e16 : x16 = 0 := by omega
  have e9 : x9 = 1 := by omega
  have e15 : x15 = 1 := by omega
  have e18 : x18 = 0 ∨ x18 = 1 := by omega
  have e12 : x12 = 0 ∨ x12 = 1 := by omega
  rcases e18 with e18|e18 <;> rcases e12 with e12|e12 <;>
    simp [e9,e15,e18,e12] at h3

#print axioms cleared_layer_conflict
#print axioms coupled_layer_conflict
#print axioms coupled_layer_independent_witnesses
end Erdos287
