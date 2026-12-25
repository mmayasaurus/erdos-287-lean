import Mathlib.Tactic
open scoped BigOperators
/-- Any two singleton witnesses to the same two-site modular row
have equal coefficients mod p. -/
theorem exact_one_coefficients (a b t p : ℕ)
    (ha : a%p=t%p) (hb : b%p=t%p) : a%p=b%p :=
  ha.trans hb.symm
/-- Equal inverse residues imply equal cofactor residues. -/
theorem inverse_coefficients_collision (p a b w : ℕ)
    (ha : (a*w)%p=1) (hb : (b*w)%p=1) (h : p.Prime) :
    a%p=b%p := by
  have hh : a*w%p=b*w%p := ha.trans hb.symm
  have hc : Nat.Coprime p w := by
    apply (Nat.Prime.coprime_iff_not_dvd h).2
    intro hd
    have h0 : p∣a*w := dvd_mul_of_dvd_right hd a
    have hmod := Nat.mod_eq_zero_of_dvd h0
    omega
  exact (Nat.ModEq.cancel_right_of_coprime hc hh)
#print axioms inverse_coefficients_collision
/-- Equal residues of two positive small cofactors are impossible
unless the cofactors coincide. -/
theorem no_high_row_collision (p a b w : ℕ)
    (hp : p.Prime) (ha : a<p) (hb : b<p)
    (h1 : (a*w)%p=1) (h2 : (b*w)%p=1) : a=b := by
  have he := inverse_coefficients_collision p a b w h1 h2 hp
  simpa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using he
#print axioms no_high_row_collision
/-- An odd cyclic permutation cannot satisfy exactly-one at every edge,
independent of the actual weights. -/
theorem odd_cycle_exact_one {n : ℕ} (x : Fin n → ℕ) (f : Equiv.Perm (Fin n))
    (k : ℕ) (hn : n=2*k+1) (h : ∀ i,x i+x (f i)=1) : False := by
  have hs : (∑ i : Fin n, (x i+x (f i))) = ∑ _i : Fin n, (1:ℕ) :=
    Finset.sum_congr rfl (fun i _=>h i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp f x] at hs
  simp at hs
  omega
#print axioms odd_cycle_exact_one
/-- For integer cofactors, equal residue and absolute difference
strictly smaller than the modulus force equality. -/
theorem no_wrap_equal (p a b : ℤ) (hp : 0<p)
    (hdiv : p∣a-b) (hlo : -p<a-b) (hhi : a-b<p) : a=b := by
  obtain ⟨k,hk⟩ := hdiv
  by_cases h : k=0
  · simp [h] at hk; omega
  · have hk' : k≤-1 ∨ 1≤k := by omega
    rcases hk' with hn|hn
    · have hle := mul_le_mul_of_nonneg_left hn (le_of_lt hp)
      nlinarith
    · have hle := mul_le_mul_of_nonneg_left hn (le_of_lt hp)
      nlinarith
#print axioms no_wrap_equal
