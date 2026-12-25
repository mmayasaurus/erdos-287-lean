import FourMask67
namespace NonAffineMenu114
def fixed : List ℕ := [24,26,28,30,31,33,34,36,37,39,41,42,45,47,49,51,52,54,55,57,58,59,60,61,63,65,68,70,71,73,75,76,79,81,82,84,86,89,91,92,94,95,97,98,101,103,105,106,108,111,113,114]
def D : ℕ := 955888052326228459513511038256280353796626534577600
def bits (m : Fin 64) (i : ℕ) : Bool := m.val.testBit i
def u (m : Fin 64) : List ℕ := fixed ++ [if bits m 0 then 43 else 44,if bits m 1 then 66 else 67,if bits m 2 then 77 else 78,if bits m 3 then 87 else 88,if bits m 4 then 99 else 100,if bits m 5 then 109 else 110]
def ordered (m : Fin 64) : List ℕ := (List.range' 24 91).filter fun n=>decide (n∈u m)
def N (m : Fin 64) : ℕ := ((ordered m).map fun n=>D/n).sum
def mass (m : Fin 64) : ℚ := ((ordered m).map fun n=>(1:ℚ)/n).sum
set_option maxHeartbeats 0
theorem all_gap (m : Fin 64) : Erdos287.smallGaps (ordered m) := by
  apply FourMask67.gapb_sound
  fin_cases m <;> decide +kernel
theorem transfer (m : Fin 64) : (D:ℚ)*mass m=(N m:ℚ) := by
  fin_cases m <;> decide +kernel
def menu : Finset (Fin 64) := {0,15,26,35,38,53}
theorem exact_menu (m : Fin 64) : N m%11=D%11 ↔ m∈menu := by
  fin_cases m <;> decide +kernel
theorem menu_card : menu.card=6 := by decide +kernel
theorem not_binary_cube (r : ℕ) : menu.card≠2^r := by
  rw [menu_card]
  intro h
  have hr : r<3 := by
    by_contra hn
    have hh : 2^3≤2^r := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  interval_cases r <;> norm_num at h
theorem menu_reject (m : Fin 64) (h : m∈menu) : N m≠D := by
  fin_cases m <;> (first | decide +kernel | contradiction)
theorem actual_exclusion (m : Fin 64) : mass m≠1 := by
  intro h
  have hh := transfer m
  rw [h,mul_one] at hh
  have hN : N m=D := by exact_mod_cast hh.symm
  exact menu_reject m ((exact_menu m).mp (by rw [hN])) hN
theorem straddle : (0 : Fin 64) ∈ menu ∧ (15 : Fin 64) ∈ menu ∧ N 0<D ∧ D<N 15 := by decide +kernel
#print axioms all_gap
#print axioms exact_menu
#print axioms not_binary_cube
#print axioms actual_exclusion
#print axioms straddle
end NonAffineMenu114
