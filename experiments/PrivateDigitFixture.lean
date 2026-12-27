import PrivateQuotientUnique
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Integer masks over actual high-prime cofactors. The local numerator
is computed on the corresponding cofactor LCM, not the global interval. -/
def digitMaskMass (L start n mask:ℕ):ℕ:=
  ∑ i∈Finset.range n, if mask.testBit i then L/(start+i) else 0
def digit11 (m:Fin 256):ℕ:=digitMaskMass 2520 2 8 m.val
def digit13 (m:Fin 64):ℕ:=digitMaskMass 420 2 6 m.val
def digit11Clear (m:Fin 256):ℕ:=digit11 m/11
def digit13Clear (m:Fin 64):ℕ:=6*(digit13 m/13)
/-- Row 13 originally has a nontrivial five-adic digit; forcing site
26 absent contracts the conditioned grid by a factor of five. -/
theorem conditioned_row13_digit:
    ∀ m:Fin 64,13∣digit13 m→¬m.val.testBit 0→5∣digit13Clear m := by decide +kernel
theorem row11_digit_menu:
    ∀ m:Fin 256,11∣digit11 m→digit11Clear m%5=0∨digit11Clear m%5=4 := by decide +kernel
theorem private_digit_fixture_exclusion (m:Fin 256) (n:Fin 64)
    (hm:11∣digit11 m) (hn:13∣digit13 n) (hc:¬n.val.testBit 0)
    (he:digit11Clear m+digit13Clear n=168):False:=by
  have hd:=Nat.dvd_iff_mod_eq_zero.mp (conditioned_row13_digit n hn hc)
  have hh:=row11_digit_menu m hm
  have hsum:=congrArg (fun z:ℕ=>z%5) he
  rw [Nat.add_mod,hd] at hsum
  rcases hh with h|h <;> rw [h] at hsum <;> norm_num at hsum
/-- Before conditioning, a genuine choice attains the target;
after conditioning, the envelope still straddles it. -/
theorem private_digit_fixture_witnesses:
    11∣digit11 0 ∧ 13∣digit13 25 ∧
    digit11Clear 0+digit13Clear 25=168 ∧
    (25:Fin 64).val.testBit 0 ∧
    11∣digit11 0 ∧ 13∣digit13 0 ∧ ¬(0:Fin 64).val.testBit 0 ∧
    digit11Clear 0+digit13Clear 0<168 ∧
    11∣digit11 255 ∧ 13∣digit13 48 ∧ ¬(48:Fin 64).val.testBit 0 ∧
    168<digit11Clear 255+digit13Clear 48 := by decide +kernel
#print axioms conditioned_row13_digit
#print axioms row11_digit_menu
#print axioms private_digit_fixture_exclusion
#print axioms private_digit_fixture_witnesses
end Erdos287

