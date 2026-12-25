module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

def menuNumerator (L : List ℕ) (m : ℕ) : ℕ :=
  ((L.zipIdx).map (fun (w,i)=>if m.testBit i then w else 0)).sum
def menu11 (m : ℕ) : ℕ := menuNumerator [60,30,20,15,12,10] m
def menu13 (m : ℕ) : ℕ := menuNumerator [60,30,20,15,12] m

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem menu11_exact :
    ∀ m : Fin 64, menu11 m % 11=0 →
      menu11 m / 11 ∈ ([0,2,5,7,10,12]:List ℕ) := by decide +kernel
theorem menu13_exact :
    ∀ m : Fin 32, menu13 m % 13=0 →
      menu13 m / 13 ∈ ([0,5,9]:List ℕ) := by decide +kernel

/-- Individually valid prime rows 11 and 13 can attain combined mass
1/4, but not while satisfying the gap between 65 and 66. -/
theorem menu_joint_conflict :
    ∀ (m : Fin 64) (n : Fin 32),menu11 m%11=0→menu13 n%13=0→
      menu11 m/11+menu13 n/13=15→
      m.val.testBit 5=false ∧ n.val.testBit 4=false := by decide +kernel

theorem menu_independent_witness :
    menu11 7%11=0 ∧ menu13 14%13=0 ∧ menu11 7/11+menu13 14/13=15 := by decide +kernel

theorem menu_joint_witnesses :
    menu11 63%11 ≠ 0 ∧
    menu11 48%11=0 ∧ menu13 0%13=0 ∧
    menu11 48/11+menu13 0/13=2 ∧ (48:ℕ).testBit 5=true ∧
    menu11 55%11=0 ∧ menu13 27%13=0 ∧
    menu11 55/11+menu13 27/13=21 ∧ (27:ℕ).testBit 4=true := by decide +kernel
#print axioms menu11_exact
#print axioms menu13_exact
#print axioms menu_joint_conflict
#print axioms menu_independent_witness
#print axioms menu_joint_witnesses
end Erdos287

namespace Erdos287
/-- The arithmetic fixture connects mask numerators to actual reciprocal
mass, rather than asserting an unrelated integer problem. -/
def menuMass (L : List ℕ) (m : ℕ) : ℚ :=
  ((L.zipIdx).map (fun (d,i)=>if m.testBit i then (1:ℚ)/d else 0)).sum

theorem menu11_mass : ∀ m : Fin 64,
    660*menuMass [11,22,33,44,55,66] m = (menu11 m:ℚ) := by decide +kernel
theorem menu13_mass : ∀ m : Fin 32,
    780*menuMass [13,26,39,52,65] m = (menu13 m:ℚ) := by decide +kernel

theorem component_menu_exact_target_conflict (m : Fin 64) (n : Fin 32)
    (h11 : menu11 m%11=0) (h13 : menu13 n%13=0)
    (hmass : menuMass [11,22,33,44,55,66] m+
      menuMass [13,26,39,52,65] n=1/4)
    (hgap : m.val.testBit 5=true∨n.val.testBit 4=true) : False := by
  have h1 := menu11_mass m
  have h2 := menu13_mass n
  have he : menu11 m/11+menu13 n/13=15 := by
    have hd1 : 11∣menu11 m := Nat.dvd_of_mod_eq_zero h11
    have hd2 : 13∣menu13 n := Nat.dvd_of_mod_eq_zero h13
    have hc1 : (menu11 m:ℚ)=11*((menu11 m/11:ℕ):ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd1).symm
    have hc2 : (menu13 n:ℚ)=13*((menu13 n/13:ℕ):ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd2).symm
    rw [hc1] at h1
    rw [hc2] at h2
    exact_mod_cast (show ((menu11 m/11:ℕ):ℚ)+((menu13 n/13:ℕ):ℚ)=15 by linarith)
  obtain ⟨h5,h4⟩ := menu_joint_conflict m n h11 h13 he
  rcases hgap with h|h <;> simp_all
#print axioms menu11_mass
#print axioms menu13_mass
#print axioms component_menu_exact_target_conflict
end Erdos287

namespace Erdos287
/-- Exact feasible mass numerators of the two rows after requiring the
only cross-row adjacency contact 65–66. -/
def menuJointValues : List ℕ := [2,5,7,9,10,11,12,14,16,17,19,21]
theorem menu_joint_all_values :
    ∀ (m : Fin 64) (n : Fin 32),
    menu11 m%11=0→menu13 n%13=0→
    (m.val.testBit 5=true∨n.val.testBit 4=true) →
    (menu11 m/11+menu13 n/13)∈menuJointValues := by decide +kernel

theorem menu_joint_values_attained :
    ∀ v : Fin 22, v.val∈menuJointValues →
      ∃ (m : Fin 64) (n : Fin 32),
        menu11 m%11=0 ∧ menu13 n%13=0 ∧
        (m.val.testBit 5=true∨n.val.testBit 4=true) ∧
        menu11 m/11+menu13 n/13=v.val := by decide +kernel
#print axioms menu_joint_all_values
#print axioms menu_joint_values_attained
end Erdos287
