import FrozenFreeQuantum
open scoped BigOperators
/-- Every sum of reciprocals of free sites is an exact integer
multiple of the complementary quantum. -/
theorem free_sum_grid (S : Finset ℕ) (B : ℕ)
    (hB:0<B) (hS : ∀ n∈S,0<n ∧ n∣B) :
    (∑ n∈S,(1:ℚ)/n)*(B:ℚ)=((∑ n∈S,B/n:ℕ):ℚ) := by
  rw [Finset.sum_mul,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hnpos,hnd⟩ := hS n hn
  have he := Nat.div_mul_cancel hnd
  have hneq : (n:ℚ)≠0 := by exact_mod_cast hnpos.ne'
  have hq : (B:ℚ)/n=((B/n:ℕ):ℚ) := by
    apply (div_eq_iff hneq).2
    exact_mod_cast he.symm
  calc
    _ = (B:ℚ)/n := by ring
    _ = _ := hq

#print axioms free_sum_grid

/-- Two different exact reciprocal masses of free-site selections
are separated by at least the lattice quantum, even for large moves. -/
theorem free_sum_separation (A C : Finset ℕ) (B : ℕ)
    (hB:0<B) (hA : ∀ n∈A,0<n ∧ n∣B) (hC : ∀ n∈C,0<n ∧ n∣B)
    (hlt : (∑ n∈C,(1:ℚ)/n)<∑ n∈A,(1:ℚ)/n) :
    (1:ℚ)/B≤(∑ n∈A,(1:ℚ)/n)-(∑ n∈C,(1:ℚ)/n) := by
  have h1 := free_sum_grid A B hB hA
  have h2 := free_sum_grid C B hB hC
  have hb : (0:ℚ)<B := by exact_mod_cast hB
  have h := mul_lt_mul_of_pos_right hlt hb
  rw [h1,h2] at h
  have hn : (∑ n∈C,B/n)<∑ n∈A,B/n := by exact_mod_cast h
  have hq : (1:ℚ)≤((∑ n∈A,B/n:ℕ):ℚ)-((∑ n∈C,B/n:ℕ):ℚ) := by
    exact_mod_cast (show (1:ℤ)≤((∑ n∈A,B/n:ℕ):ℤ)-((∑ n∈C,B/n:ℕ):ℤ) by omega)
  apply (div_le_iff₀ hb).2
  rwa [sub_mul,h1,h2]
#print axioms free_sum_separation

/-- An approximation *strictly* better than one quantum is exact,
provided its target lies on the same complementary lattice. -/
theorem free_grid_strict_exact (S : Finset ℕ) (B K : ℕ)
    (hB:0<B) (hS : ∀ n∈S,0<n ∧ n∣B)
    (hlo : 0≤(K:ℚ)/B-(∑ n∈S,(1:ℚ)/n))
    (hhi : (K:ℚ)/B-(∑ n∈S,(1:ℚ)/n)<1/(B:ℚ)) :
    (∑ n∈S,(1:ℚ)/n)=(K:ℚ)/B := by
  have h := free_sum_grid S B hB hS
  have hb : (0:ℚ)<B := by exact_mod_cast hB
  have hq := mul_nonneg hlo hb.le
  have hr := mul_lt_mul_of_pos_right hhi hb
  rw [sub_mul,div_mul_cancel₀ _ hb.ne',h] at hq hr
  rw [div_mul_cancel₀ _ hb.ne'] at hr
  have hn : (∑ n∈S,B/n)≤K := by exact_mod_cast (sub_nonneg.mp hq)
  have hc : K< (∑ n∈S,B/n)+1 := by
    have hh : (K:ℚ)<((∑ n∈S,B/n:ℕ):ℚ)+1 := by linarith
    exact_mod_cast hh
  have he : (∑ n∈S,B/n)=K := by omega
  rw [he] at h
  exact (eq_div_iff hb.ne').2 h
#print axioms free_grid_strict_exact
