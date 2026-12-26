import Mathlib.Tactic
/-- Every site in this residue class and both its neighbors avoid
p and 2p for primes p>7. This gives a uniformly spaced supply of
potential optional holes even after the top-prime omissions. -/
theorem forced_hole_safe_residue (n p : ℕ) (hn : n%210=55)
    (hp : p.Prime) (h7 : 7 < p) :
    n-1≠p ∧ n-1≠2*p ∧ n≠p ∧ n≠2*p ∧ n+1≠p ∧ n+1≠2*p := by
  have h3 : 3∣n-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h5 : 5∣n := Nat.dvd_of_mod_eq_zero (by omega)
  have h7' : 7∣n+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hnot (d : ℕ) (hd : d.Prime) (hd2 : 2 < d) (hdp : d < p) : ¬d∣p ∧ ¬d∣2*p := by
    have hnp : ¬d∣p := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    refine ⟨hnp,?_⟩
    intro h
    rcases hd.dvd_mul.mp h with hh|hh
    · have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    · exact hnp hh
  have h3' := hnot 3 (by decide) (by decide) (by omega)
  have h5' := hnot 5 (by decide) (by decide) (by omega)
  have h7'' := hnot 7 (by decide) (by decide) h7
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h; exact h3'.1 (h ▸ h3)
  · intro h; exact h3'.2 (h ▸ h3)
  · intro h; exact h5'.1 (h ▸ h5)
  · intro h; exact h5'.2 (h ▸ h5)
  · intro h; exact h7''.1 (h ▸ h7')
  · intro h; exact h7''.2 (h ▸ h7')
#print axioms forced_hole_safe_residue

theorem safe_residue_in_every_210 (a : ℕ) :
    ∃ n,a≤n ∧ n < a+210 ∧ n%210=55 := by
  refine ⟨a+(55+210-a%210)%210,?_⟩
  omega
#print axioms safe_residue_in_every_210
