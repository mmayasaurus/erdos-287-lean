import FourMask67
import IndependentGapGeometry
namespace RemoteSwap78
def D : ℕ := 410555180440430163438262940577600
def opt : List ℕ := [57,69,30,64,67,75,45,59,50,72]
def fixed : List ℕ := (List.range' 27 52).filter fun n=>!decide (n∈opt)
def ordered (a b c d e : Bool) : List ℕ :=
  (List.range' 27 52).filter fun n=>decide (n∈fixed++[if a then 57 else 69,if b then 30 else 64,if c then 67 else 75,if d then 45 else 59,if e then 50 else 72])
def N (a b c d e : Bool) : ℕ := ((ordered a b c d e).map fun n=>D/n).sum
def mass (a b c d e : Bool) : ℚ := ((ordered a b c d e).map fun n=>(1:ℚ)/n).sum
set_option maxHeartbeats 0
theorem all_gap (a b c d e : Bool) : Erdos287.smallGaps (ordered a b c d e) := by
  apply FourMask67.gapb_sound
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem transfer (a b c d e : Bool) : (D:ℚ)*mass a b c d e=(N a b c d e:ℚ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel
theorem joint_mask (a b c d e : Bool) (h27 : N a b c d e%27=D%27)
    (h25 : N a b c d e%25=D%25) :
    a=true ∧ b=false ∧ c=false ∧ d=true ∧ e=true := by
  have hh : ∀ a b c d e : Bool, N a b c d e%27=D%27 → N a b c d e%25=D%25 →
      a=true ∧ b=false ∧ c=false ∧ d=true ∧ e=true := by
    decide +kernel
  exact hh a b c d e h27 h25

theorem row27_straddle :
    N false false false false false%27=D%27 ∧ N true true true true true%27=D%27 ∧
    N false false false false false<D ∧ D<N true true true true true := by decide +kernel
theorem row25_straddle :
    N false false true false false%25=D%25 ∧ N true true true true false%25=D%25 ∧
    N false false true false false<D ∧ D<N true true true true false := by decide +kernel
theorem exclusion (a b c d e : Bool) : mass a b c d e≠1 := by
  intro h
  have he := transfer a b c d e
  rw [h,mul_one] at he
  have hN : N a b c d e=D := by exact_mod_cast he.symm
  obtain ⟨ha,hb,hc,hd,he⟩ := joint_mask a b c d e (by rw [hN]) (by rw [hN])
  subst a; subst b; subst c; subst d; subst e
  exact (show N true false false true true≠D by decide +kernel) hN
#print axioms all_gap
#print axioms joint_mask
#print axioms row27_straddle
#print axioms row25_straddle
#print axioms exclusion
end RemoteSwap78
