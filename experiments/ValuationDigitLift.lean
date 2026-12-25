module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
namespace Erdos287

/-- A consecutive cofactor interval of width at least p-1 contains
a representative of every residue modulo p. -/
theorem full_residue_interval (p a b r : ℕ)
    (hp : 0 < p) (hw : a+p-1≤b) (hr : r<p) :
    ∃ c : ℕ, a≤c ∧ c≤b ∧ c%p=r := by
  let c := a+(r+p-a%p)%p
  have ha : a%p<p := Nat.mod_lt _ hp
  have hbound : (r+p-a%p)%p<p := Nat.mod_lt _ hp
  refine ⟨c,by dsimp [c]; omega,by dsimp [c]; omega,?_⟩
  dsimp [c]
  rw [← Nat.mod_add_mod]
  have hsum : a%p+(r+p-a%p)=r+p := by omega
  calc
    (a%p + (r+p-a%p)%p)%p =
      (a%p + (r+p-a%p))%p := by rw [Nat.add_mod_mod]
    _ = r := by rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- At a nonzero carry, one new cofactor from a complete residue
interval suffices to cancel the next digit. This is an exact local
congruence, not an exact reciprocal-sum completion. -/
theorem single_digit_inverse_lift (p a b : ℕ) [Fact p.Prime]
    (C : ZMod p) (hC : C≠0) (hw : a+p-1≤b) :
    ∃ c : ℕ, a≤c ∧ c≤b ∧ (c : ZMod p)≠0 ∧ C+1/(c : ZMod p)=0 := by
  have hp := (Fact.out : p.Prime).pos
  let r : ZMod p := (-C)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hC)
  obtain ⟨c,hca,hcb,hc⟩ := full_residue_interval p a b r.val hp hw (ZMod.val_lt r)
  have hcast : (c : ZMod p)=r := by
    rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff]
    exact hc.trans (Nat.mod_eq_of_lt (ZMod.val_lt r)).symm
  refine ⟨c,hca,hcb,by rwa [hcast],?_⟩
  rw [hcast]
  simp [r]
/-- Add one cofactor at exactly the next valuation level. An old
cleared numerator p^h*C becomes divisible by p^(h+1) if the new
weight is congruent to -C modulo p (using unchanged clearing factor). -/
theorem carry_digit_add (p h C V : ℕ) (he : p ∣ C+V) :
    p^(h+1) ∣ p^h*C+p^h*V := by
  obtain ⟨q,hq⟩ := he
  refine ⟨q,?_⟩
  rw [← Nat.mul_add,hq,pow_succ]
  ring
/-- Retaining all sites outside a prime-power truncation leaves
no two consecutive omissions, regardless of how the high layer is
chosen. -/
theorem sparse_valuation_omissions_gap (P : ℕ) (S : ℕ → Bool)
    (hP : 2≤P) (hS : ∀ n, ¬ P∣n → S n=true) :
    ∀ n, S n=true ∨ S (n+1)=true := by
  intro n
  by_contra! h
  have h1 : P∣n := by by_contra hn; exact h.1 (hS n hn)
  have h2 : P∣n+1 := by by_contra hn; exact h.2 (hS (n+1) hn)
  have h := (Nat.dvd_add_iff_right h1).mpr h2
  have := Nat.le_of_dvd (by decide : 0<1) h
  omega
#print axioms sparse_valuation_omissions_gap
#print axioms carry_digit_add
#print axioms full_residue_interval
#print axioms single_digit_inverse_lift
end Erdos287
