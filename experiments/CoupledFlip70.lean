import NonAffineMenu114
open scoped BigOperators
namespace CoupledFlip70
def D : ℕ := 79211881234889091923261227200
def opt : List ℕ := [58,59,60,61,54,47]
def ordered (m : Fin 64) : List ℕ :=
  (List.range' 25 46).filter fun n=> decide (n≠50) && (!(decide (n∈opt)) || m.val.testBit (opt.idxOf n))
def N (m : Fin 64) : ℕ := ((ordered m).map fun n=>D/n).sum
def mass (m : Fin 64) : ℚ := ((ordered m).map fun n=>(1:ℚ)/n).sum
def menu : Finset (Fin 64) := {5,28,35,58}
set_option maxHeartbeats 0
theorem transfer (m : Fin 64) : (D:ℚ)*mass m=(N m:ℚ) := by
  fin_cases m <;> decide +kernel
theorem exact_menu (m : Fin 64) : N m%211=D%211 ↔ m∈menu := by
  fin_cases m <;> decide +kernel
theorem toggle_merge (m : Fin 64) :
    m∈menu ∧ FourMask67.gapb (ordered m)=true ↔ m=5 ∨ m=58 := by
  fin_cases m <;> decide +kernel
theorem mass_straddle : N 5<D ∧ D<N 58 := by decide +kernel
theorem exclusion (m : Fin 64) (hg : FourMask67.gapb (ordered m)=true) : mass m≠1 := by
  intro h
  have hh := transfer m
  rw [h,mul_one] at hh
  have hN : N m=D := by exact_mod_cast hh.symm
  rcases (toggle_merge m).mp ⟨(exact_menu m).mp (by rw [hN]),hg⟩ with rfl|rfl
  · exact (ne_of_lt mass_straddle.1) hN
  · exact (ne_of_gt mass_straddle.2) hN
#print axioms exact_menu
#print axioms toggle_merge
#print axioms exclusion
end CoupledFlip70
