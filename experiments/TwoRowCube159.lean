import FourMask67
namespace TwoRowCube159
def fixed : List ℕ := [36,37,39,40,41,42,44,46,47,49,52,53,55,56,58,59,61,62,64,65,67,68,70,71,73,76,77,79,80,82,83,85,86,88,90,91,93,94,96,97,99,102,103,105,106,108,109,111,112,114,116,117,119,121,123,126,128,129,131,132,134,135,137,139,140,142,143,145,146,148,151,153,155,156,158,159]
def D : ℕ := 117671955487901874837890815641362681946988303003141220897970719568000
def u (a b c d e : Bool) : List ℕ := fixed++[if a then 50 else 51,if b then 74 else 75,if c then 100 else 101,if d then 124 else 125,if e then 149 else 150]
def ordered (a b c d e : Bool) : List ℕ := (List.range' 36 124).filter fun n=>decide (n∈u a b c d e)
def N (a b c d e : Bool) : ℕ := ((ordered a b c d e).map fun n=>D/n).sum
def mass (a b c d e : Bool) : ℚ := ((ordered a b c d e).map fun n=>(1:ℚ)/n).sum
set_option maxHeartbeats 0
theorem all_gap (a b c d e : Bool) : Erdos287.smallGaps (ordered a b c d e) := by
  apply FourMask67.gapb_sound
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem transfer (a b c d e : Bool) : (D:ℚ)*mass a b c d e=(N a b c d e:ℚ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem first_row (a b c d e : Bool) : N a b c d e%25=D%25 ↔ b= !a ∧ d=true ∧ e= !c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem next_row (a c : Bool) : N a (!a) c true (!c)%81=D%81 ↔ a≠c := by
  cases a <;> cases c <;> decide +kernel
theorem first_straddle : N false true false true true<D ∧ D<N true false true true false := by decide +kernel
theorem second_upper (a c : Bool) (h : a≠c) : N a (!a) c true (!c)<D := by
  cases a <;> cases c <;> simp_all <;> decide +kernel
theorem exclusion (a b c d e : Bool) : mass a b c d e≠1 := by
  intro h
  have he := transfer a b c d e
  rw [h,mul_one] at he
  have hN : N a b c d e=D := by exact_mod_cast he.symm
  obtain ⟨hb,hd,he⟩ := (first_row a b c d e).mp (by rw [hN])
  subst b; subst d; subst e
  have h₂ := (next_row a c).mp (by rw [hN])
  exact (ne_of_lt (second_upper a c h₂)) hN
#print axioms first_row
#print axioms next_row
#print axioms exclusion
#print axioms first_straddle
end TwoRowCube159
