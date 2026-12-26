import RemoteSwap78
namespace JointRemote58
def D : ℕ := 164249358725037825439200
def opt : List ℕ := [19,45,22,42,25,52,28,54,32,40,34,50,36,57]
def fixed : List ℕ := (List.range' 18 41).filter fun n=>!decide (n∈opt)
def ordered (m : Fin 128) : List ℕ :=
 (List.range' 18 41).filter fun n=>decide (n∈fixed++[if m.val.testBit 0 then 19 else 45,if m.val.testBit 1 then 22 else 42,if m.val.testBit 2 then 25 else 52,if m.val.testBit 3 then 28 else 54,if m.val.testBit 4 then 32 else 40,if m.val.testBit 5 then 34 else 50,if m.val.testBit 6 then 36 else 57])
def N (m : Fin 128) : ℕ := ((ordered m).map fun n=>D/n).sum
def mass (m : Fin 128) : ℚ := ((ordered m).map fun n=>(1:ℚ)/n).sum
def menu27 : Finset (Fin 128) := {2,6,18,22,34,38,50,54}
def menu25 : Finset (Fin 128) := {32,34,40,42,96,98,104,106}
set_option maxHeartbeats 0
theorem all_gap (m : Fin 128) : Erdos287.smallGaps (ordered m) := by
  apply FourMask67.gapb_sound
  fin_cases m <;> decide +kernel
theorem transfer (m : Fin 128) : (D:ℚ)*mass m=(N m:ℚ) := by
  fin_cases m <;> decide +kernel
theorem rows (m : Fin 128) : (N m%27=D%27 ↔ m∈menu27) ∧ (N m%25=D%25 ↔ m∈menu25) := by
  fin_cases m <;> decide +kernel
theorem menus : menu27.card=8 ∧ menu25.card=8 ∧ menu27∩menu25={34} := by decide +kernel
theorem exclusion (m : Fin 128) : mass m≠1 := by
  intro h
  have hh := transfer m
  rw [h,mul_one] at hh
  have hN : N m=D := by exact_mod_cast hh.symm
  have hm : m∈menu27∩menu25 := Finset.mem_inter.mpr ⟨(rows m).1.mp (by rw [hN]),(rows m).2.mp (by rw [hN])⟩
  rw [menus.2.2,Finset.mem_singleton] at hm
  subst m
  exact (show N 34≠D by decide +kernel) hN
#print axioms all_gap
#print axioms rows
#print axioms menus
#print axioms exclusion
end JointRemote58

namespace JointRemote58
theorem row_envelopes :
    (2:Fin 128)∈menu27 ∧ (54:Fin 128)∈menu27 ∧ N 2<D ∧ D<N 54 ∧
    (32:Fin 128)∈menu25 ∧ (106:Fin 128)∈menu25 ∧ N 32<D ∧ D<N 106 := by decide +kernel
#print axioms row_envelopes
end JointRemote58
