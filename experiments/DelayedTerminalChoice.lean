import TerminalSignedBudget
open scoped BigOperators
namespace Erdos287

/-- Two sites with a common prime-power carrier, separated by p^(j-1)
in the cofactor, make an exact terminal digit move. -/
theorem delayed_terminal_difference (p j c:ℕ) (hp:0<p) (hc:0<c) :
    (1:ℚ)/(p^(j+1)*c:ℕ)-1/(p^(j+1)*(c+p^j):ℕ)=
      1/(p*c*(c+p^j):ℕ) := by
  push_cast
  have hp':(0:ℚ)<p:=by exact_mod_cast hp
  have hc':(0:ℚ)<c:=by exact_mod_cast hc
  have hpow:(0:ℚ)<(p:ℚ)^j:=pow_pos hp' _
  rw [pow_succ]
  field_simp
  <;> ring

/-- A delayed pair cannot preserve a terminal grid at or below the
first allowed denominator, even though it changes only one p-digit. -/
theorem delayed_terminal_grid_barrier (p j c a B:ℕ) (hp:0<p) (hc:0<c)
    (ha:a≤p^(j+1)*c) (hB:0<B) (hsmall:B≤a) :
    ¬ p*c*(c+p^j)∣B := by
  intro hd
  have h1:=Nat.le_of_dvd hB hd
  have hpos:0<p*c*c:=Nat.mul_pos (Nat.mul_pos hp hc) hc
  have hcalc:p*c*(c+p^j)=p*c*c+p^(j+1)*c:=by rw [pow_succ]; ring
  omega

theorem delayed_terminal_example :
    (1:ℚ)/50-1/175=1/70 ∧ 70∣Nat.lcmUpto 7 := by decide +kernel

#print axioms delayed_terminal_difference
#print axioms delayed_terminal_grid_barrier
#print axioms delayed_terminal_example
end Erdos287
