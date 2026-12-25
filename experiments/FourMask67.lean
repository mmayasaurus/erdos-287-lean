import IndependentZeroFlips
import IntervalFamilyBridge
namespace FourMask67
def fixed : List ℕ := [15,18,20,23,26,29,32,35,38,41,44,47,50,52,54,57,60,63,65,67,16,24,30,34,37,40,46,59,62]
def D : ℕ := 79211881234889091923261227200
def u (a b c d e : Bool) : List ℕ := fixed ++ [if a then 21 else 22,if b then 27 else 28,if c then 42 else 43,if d then 48 else 49,if e then 55 else 56]
def ordered (a b c d e : Bool) : List ℕ := (List.range' 15 53).filter fun n=>decide (n∈u a b c d e)
def N (a b c d e : Bool) : ℕ := ((ordered a b c d e).map fun n=>D/n).sum
def mass (a b c d e : Bool) : ℚ := ((ordered a b c d e).map fun n=>(1:ℚ)/n).sum
def gapb : List ℕ → Bool
  | [] | [_] => true
  | a::b::xs => decide (a<b ∧ b≤a+2) && gapb (b::xs)
theorem gapb_sound : ∀ L : List ℕ, gapb L=true → Erdos287.smallGaps L
  | [], _ => trivial
  | [_], _ => trivial
  | a::b::xs, h => by
    simp only [gapb,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,gapb_sound (b::xs) h.2⟩
set_option maxHeartbeats 0
theorem all_gap (a b c d e : Bool) : Erdos287.smallGaps (ordered a b c d e) := by
  apply gapb_sound
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem transfer (a b c d e : Bool) : (D:ℚ)*mass a b c d e=(N a b c d e:ℚ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem row_menu (a b c d e : Bool) :
    N a b c d e % 49 = D%49 ↔ b= !a ∧ d=true ∧ e= !c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem compressed_mass (a c : Bool) :
    (N a (!a) c true (!c):ℤ) =
    (N false true false true true:ℤ) +
    (if a then (N true false false true true:ℤ)-N false true false true true else 0)+
    (if c then (N false true true true false:ℤ)-N false true false true true else 0) := by
  cases a <;> cases c <;> decide +kernel
theorem compressed_reject (a c : Bool) : N a (!a) c true (!c)≠D := by
  cases a <;> cases c <;> decide +kernel
theorem actual_exclusion (a b c d e : Bool) : mass a b c d e≠1 := by
  intro h
  have hh := transfer a b c d e
  rw [h,mul_one] at hh
  have hN : N a b c d e=D := by exact_mod_cast hh.symm
  obtain ⟨hb,hd,he⟩ := (row_menu a b c d e).mp (by rw [hN])
  subst b; subst d; subst e
  exact compressed_reject a c hN
theorem straddle : N false true false true true<D ∧ D<N true false true true false := by decide +kernel
#print axioms all_gap
#print axioms row_menu
#print axioms compressed_mass
#print axioms actual_exclusion
#print axioms straddle
end FourMask67
