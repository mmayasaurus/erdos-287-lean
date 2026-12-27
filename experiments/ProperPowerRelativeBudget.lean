import ProperPowerUnionBudget
import Mathlib.Tactic
namespace Erdos287

/-- If the multiplier pool is at least M/(C A), enough growth in
both T and sqrt(M) makes the aggregate contact budget at most T/D.
All constants are explicit; this is purely finite arithmetic. -/
theorem power_contact_relative_budget (M A T B C D:ℕ)
    (hA:0<A) (hC:0<C) (hscale:M≤C*A*T)
    (hT:2*D*B≤T) (hM:2*C*D*B≤M.sqrt) :
    D*(B*(M.sqrt/A+1))≤T := by
  let Y := D*B
  have hY : 2*Y≤T:=by dsimp [Y]; nlinarith
  have hCY : 2*C*Y≤M.sqrt:=by dsimp [Y]; nlinarith
  have h1 : (2*C*Y)*M.sqrt ≤ M.sqrt*M.sqrt :=
    Nat.mul_le_mul_right _ hCY
  have h2 : M.sqrt*M.sqrt ≤ M := Nat.sqrt_le M
  have h3 : 2*C*Y*M.sqrt≤C*(A*T) := by
    calc
      _ ≤ M.sqrt*M.sqrt := h1
      _ ≤ M := h2
      _ ≤ C*A*T := hscale
      _ = C*(A*T) := by ring
  have h4:C*(2*Y*M.sqrt)≤C*(A*T):=by convert h3 using 1 <;> ring
  have h5:2*Y*M.sqrt≤A*T:=Nat.le_of_mul_le_mul_left h4 hC
  have h6: (M.sqrt/A)*A≤M.sqrt := Nat.div_mul_le_self _ _
  have h7: (2*Y)*((M.sqrt/A)*A)≤(2*Y)*M.sqrt:=Nat.mul_le_mul_left _ h6
  have h8:A*(2*Y*(M.sqrt/A))≤A*T:=by
    calc
      _ = (2*Y)*((M.sqrt/A)*A) := by ring
      _ ≤ (2*Y)*M.sqrt := h7
      _ ≤ A*T := h5
  have h9:2*Y*(M.sqrt/A)≤T:=Nat.le_of_mul_le_mul_left h8 hA
  have h10:2*(Y*(M.sqrt/A+1))≤2*T:=by nlinarith
  have h11:Y*(M.sqrt/A+1)≤T:=by omega
  simpa [Y,mul_assoc] using h11

#print axioms power_contact_relative_budget
end Erdos287

namespace Erdos287
/-- At most a 1/D fraction of a pool is lost to all proper powers,
under explicit scale and pool-size inequalities. -/
theorem proper_power_contact_fraction (p l e M K C D:ℕ)
    [NeZero (p^e)] [NeZero l] [NeZero (p^e*l)]
    (hp:p.Prime) (hl:l.Prime) (hl2:l≠2) (hne:p≠l) (he:0<e)
    (T S:Finset ℕ) (hS:S⊆T) (hC:0<C)
    (hscale:M≤C*(p^e*l)*T.card)
    (hT:2*D*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤T.card)
    (hM:2*C*D*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤M.sqrt)
    (h:∀ s∈S, ∃ m j r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤j ∧ 2≤r ∧ r^j≤M ∧
      ((p^e*l:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) :
    D*S.card≤T.card := by
  have hB := all_proper_power_contacts_below p l e M K hp hl hl2 hne he T S hS h
  have hA : 0<p^e*l := Nat.mul_pos (pow_pos hp.pos _) hl.pos
  have hR := power_contact_relative_budget M (p^e*l) T.card
    ((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M))) C D hA hC hscale hT hM
  exact (Nat.mul_le_mul_left D hB).trans (by convert hR using 1 <;> ring)

#print axioms proper_power_contact_fraction
end Erdos287

namespace Erdos287
/-- The proper-power estimate has a genuine vanishing-fraction
consequence for growing pools: if both normalized sizes diverge,
every fixed loss denominator D eventually works. -/
theorem eventually_power_contact_relative_budget
    (M A T B:ℕ→ℕ) (C:ℕ) (hC:0<C)
    (hA:∀ n,0<A n) (hscale:∀ n,M n≤C*A n*T n)
    (hT:∀ D:ℕ, ∀ᶠ n in Filter.atTop,2*D*B n≤T n)
    (hM:∀ D:ℕ, ∀ᶠ n in Filter.atTop,2*C*D*B n≤(M n).sqrt) :
    ∀ D:ℕ, ∀ᶠ n in Filter.atTop, D*(B n*((M n).sqrt/A n+1))≤T n := by
  intro D
  filter_upwards [hT D,hM D] with n hnT hnM
  exact power_contact_relative_budget (M n) (A n) (T n) (B n) C D (hA n) hC (hscale n) hnT hnM

#print axioms eventually_power_contact_relative_budget
end Erdos287
