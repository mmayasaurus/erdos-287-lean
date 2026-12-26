import ClearMassWeighted
open scoped BigOperators
namespace Erdos287

/-- Explicit reciprocal weight shift at most 1/(a*(a-1)), uniform
    throughout the interval. -/
theorem reciprocal_shift_bound (a n : ℕ) (ha:2≤a) (hn:a≤n) :
    (1:ℚ)/(n+1)≤(1:ℚ)/n+1/((a:ℚ)*(a-1)) ∧
    (1:ℚ)/((n-1:ℕ):ℚ)≤(1:ℚ)/n+1/((a:ℚ)*(a-1)) := by
  have ha0 : (0:ℚ)<a := by exact_mod_cast (show 0<a by omega)
  have ha1 : (0:ℚ)<(a:ℚ)-1 := by
    have h : (1:ℚ)<a := by exact_mod_cast (show 1<a by omega)
    linarith
  have hn0 : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (0:ℚ)<(n:ℚ)-1 := by
    have h : (1:ℚ)<n := by exact_mod_cast (show 1<n by omega)
    linarith
  have hna : (a:ℚ)≤n := by exact_mod_cast hn
  have h₁ : (1:ℚ)/(n+1)≤1/n :=
    (div_le_div_iff_of_pos_left (by norm_num : (0:ℚ)<1) (by positivity : 0<(n:ℚ)+1) hn0).2 (by linarith)
  have h₂ : (0:ℚ)≤1/((a:ℚ)*(a-1)) := by positivity
  refine ⟨h₁.trans (by linarith),?_⟩
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hpn : (0:ℚ)<(n:ℚ)*((n:ℚ)-1) := mul_pos hn0 hn1
  have hpa : (0:ℚ)<(a:ℚ)*((a:ℚ)-1) := mul_pos ha0 ha1
  have hmul : (a:ℚ)*(a-1)≤(n:ℚ)*(n-1) := by
    exact mul_le_mul hna (by linarith) ha1.le hn0.le
  have he : (1:ℚ)/((n:ℚ)-1)-1/n=1/((n:ℚ)*(n-1)) := by
    field_simp
    ring
  have hdiv := (div_le_div_iff_of_pos_left (by norm_num : (0:ℚ)<1) hpn hpa).2 hmul
  linarith

theorem reciprocal_clear_mass_envelope (S : Finset ℕ) (a b : ℕ)
    (ha:2≤a) (hS:S⊆Finset.Icc a b) :
    3*(∑ n∈S,(1:ℚ)/n)≤2*(∑ n∈Finset.Icc a b,(1:ℚ)/n)+
      (∑ n∈clearSites S a b,(1:ℚ)/n)+1/(a:ℚ)+1/(b:ℚ)+
      2*(1/((a:ℚ)*(a-1)))*(Finset.Icc a b\S).card := by
  apply selected_weight_two_thirds S a b hS (by omega) (fun n=>(1:ℚ)/n)
    (fun n=>by positivity)
  intro n hn
  simpa using reciprocal_shift_bound a n ha (Finset.mem_Icc.mp hn).1

#print axioms reciprocal_shift_bound
#print axioms reciprocal_clear_mass_envelope
end Erdos287
