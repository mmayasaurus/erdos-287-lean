module

public import LucasHalf

@[expose] public section

namespace Erdos287

def natProduct : List Nat → Nat
  | [] => 1
  | x :: xs => x * natProduct xs

/-- A supplied list of prime factors covers every nontrivial divisor of its product. -/
theorem product_factor_cover (fs : List Nat) (k : Nat)
    (primeFs : ∀ p ∈ fs, 1 < p ∧ (∀ d, d ∣ p → 1 < d → d < p → False))
    (hk : k ∣ natProduct fs) (hgt : 1 < k) : ∃ p ∈ fs, p ∣ k := by
  induction fs with
  | nil =>
    simp [natProduct] at hk
    omega
  | cons p tail ih =>
    by_cases dp : p ∣ k
    · exact ⟨p, by simp, dp⟩
    obtain ⟨hp, hp'⟩ := primeFs p (by simp)
    have hg : k.gcd p = 1 := by
      have hl := Nat.le_of_dvd (by omega : 0 < p) (Nat.gcd_dvd_right k p)
      have hpos := Nat.gcd_pos_of_pos_right k (by omega : 0 < p)
      have hn : k.gcd p ≠ p := fun he => dp (he ▸ Nat.gcd_dvd_left k p)
      by_cases h : k.gcd p = 1
      · exact h
      · exfalso
        exact hp' _ (Nat.gcd_dvd_right k p) (by omega) (by omega)
    have hdiv : k ∣ natProduct tail := by
      simp only [natProduct] at hk
      have hh := Nat.gcd_mul_right_dvd_mul_gcd k p (natProduct tail)
      rw [Nat.gcd_eq_left hk, hg, Nat.one_mul] at hh
      exact Nat.dvd_trans hh (Nat.gcd_dvd_right _ _)
    obtain ⟨q,hq,hdq⟩ := ih (fun a ha => primeFs a (List.mem_cons_of_mem _ ha)) hdiv
    exact ⟨q,List.mem_cons_of_mem _ hq,hdq⟩

theorem no_proper_divisor_of_factored_order (p a f : Nat) (fs : List Nat)
    (hp : 1 < p) (hfac : natProduct fs = p-1)
    (primeFs : ∀ q ∈ fs, 1 < q ∧ (∀ d, d ∣ q → 1 < d → d < q → False))
    (bound : p-1 < 2^f)
    (hfull : powModFuel a p f (p-1) = 1)
    (hshort : ∀ q ∈ fs, powModFuel a p f ((p-1)/q) ≠ 1)
    (d : Nat) (hd : d ∣ p) (hgt : 1 < d) (hlt : d < p) : False := by
  rw [powModFuel_correct _ _ _ _ bound] at hfull
  apply full_order_no_proper_divisor a p hp hfull _ d hd hgt hlt
  apply certify_full_order a p (p-1) fs hp (by omega) hfull
  · intro q hq
    rw [← powModFuel_correct _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound)]
    exact hshort q hq
  · intro k hk hgt
    exact product_factor_cover fs k primeFs (hfac.symm ▸ hk) hgt

#print axioms no_proper_divisor_of_factored_order
end Erdos287
