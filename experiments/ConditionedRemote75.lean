import JointRemote58
namespace ConditionedRemote75
def D : ℕ := 410555180440430163438262940577600
def forced : List ℕ := [41,43,47,53,59,61,67,71,73]
def opt : List ℕ := [21,45,25,49,27,51,30,55,33,57,35,63,38,65]
def fixed : List ℕ := (List.range' 20 56).filter fun n=>!decide (n∈opt++forced)
def ordered (m : Fin 128) : List ℕ :=
 (List.range' 20 56).filter fun n=>decide (n∈fixed++[if m.val.testBit 0 then 21 else 45,if m.val.testBit 1 then 25 else 49,if m.val.testBit 2 then 27 else 51,if m.val.testBit 3 then 30 else 55,if m.val.testBit 4 then 33 else 57,if m.val.testBit 5 then 35 else 63,if m.val.testBit 6 then 38 else 65])
def N (m : Fin 128) : ℕ := ((ordered m).map fun n=>D/n).sum
def mass (m : Fin 128) : ℚ := ((ordered m).map fun n=>(1:ℚ)/n).sum
def menu9 : Finset (Fin 128) := {5,7,13,15,21,23,29,31,69,71,77,79,85,87,93,95}
def menu25 : Finset (Fin 128) := {33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93}
set_option maxHeartbeats 0
theorem all_gap (m : Fin 128) : Erdos287.smallGaps (ordered m) := by
  apply FourMask67.gapb_sound
  fin_cases m <;> decide +kernel
theorem all_forced (m : Fin 128) : ∀ d∈forced,d∉ordered m := by
  fin_cases m <;> decide +kernel
theorem high_prime_complete : ∀ p : Fin 76, p.val.Prime → 75 < 2*p.val → p.val∈forced := by decide +kernel
theorem transfer (m : Fin 128) : (D:ℚ)*mass m=(N m:ℚ) := by
  fin_cases m <;> decide +kernel
theorem rows (m : Fin 128) : (N m%9=D%9 ↔ m∈menu9) ∧ (N m%25=D%25 ↔ m∈menu25) := by
  fin_cases m <;> decide +kernel
theorem menus : menu9.card=16 ∧ menu25.card=16 ∧ menu9∩menu25={69,77,85,93} := by decide +kernel
theorem joint_above : ∀ m : Fin 128,m∈menu9∩menu25 → D < N m := by decide +kernel
theorem exclusion (m : Fin 128) : mass m≠1 := by
  intro h
  have hh := transfer m
  rw [h,mul_one] at hh
  have hN : N m=D := by exact_mod_cast hh.symm
  have hm : m∈menu9∩menu25 := Finset.mem_inter.mpr ⟨(rows m).1.mp (by rw [hN]),(rows m).2.mp (by rw [hN])⟩
  have hh := joint_above m hm
  omega
#print axioms all_gap
#print axioms all_forced
#print axioms high_prime_complete
#print axioms rows
#print axioms menus
#print axioms exclusion
end ConditionedRemote75

namespace ConditionedRemote75
theorem row_envelopes :
    (5:Fin 128)∈menu9 ∧ (95:Fin 128)∈menu9 ∧ N 5 < D ∧ D < N 95 ∧
    (65:Fin 128)∈menu25 ∧ (61:Fin 128)∈menu25 ∧ N 65 < D ∧ D < N 61 := by decide +kernel
#print axioms row_envelopes
end ConditionedRemote75
