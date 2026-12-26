import RemoteSwap78
namespace TwoPhase73
def D : ℕ := 410555180440430163438262940577600
def ordered (x y : Bool) : List ℕ :=
  (List.range' 17 57).filter fun n=>if 23≤n ∧ n≤40 then (decide (n%2=1))==x else
    if 46≤n ∧ n≤67 then (decide (n%2=0))==y else true
def N (x y : Bool) : ℕ := ((ordered x y).map fun n=>D/n).sum
def mass (x y : Bool) : ℚ := ((ordered x y).map fun n=>(1:ℚ)/n).sum
set_option maxHeartbeats 0
theorem all_gap (x y : Bool) : Erdos287.smallGaps (ordered x y) := by
  apply FourMask67.gapb_sound
  cases x <;> cases y <;> decide +kernel
theorem transfer (x y : Bool) : (D:ℚ)*mass x y=(N x y:ℚ) := by
  cases x <;> cases y <;> decide +kernel
theorem row3 (x y : Bool) : N x y%3=D%3 ↔ x=y := by cases x <;> cases y <;> decide +kernel
theorem row11 (x y : Bool) : N x y%11=D%11 ↔ x≠y := by cases x <;> cases y <;> decide +kernel
theorem straddle : N false false<D ∧ D<N true true := by decide +kernel
theorem exclusion (x y : Bool) : mass x y≠1 := by
  intro h
  have he := transfer x y
  rw [h,mul_one] at he
  have hN : N x y=D := by exact_mod_cast he.symm
  exact (row11 x y).mp (by rw [hN]) ((row3 x y).mp (by rw [hN]))
#print axioms all_gap
#print axioms row3
#print axioms row11
#print axioms straddle
#print axioms exclusion
end TwoPhase73
