import Mathlib.Tactic
namespace Erdos287
open scoped BigOperators

/-- Choose a common integer multiple of all the participating
denominators. The two endpoints are on opposite sides of K/2.
The parameters j≥1 are arbitrary, giving an unbounded supply
of equal-increment switches on suitable integer scales. -/
theorem equal_increment_rational_family (K j : ℚ) (hK : 0 < K) (hj : 1  ≤  j) :
    let x := K*j/(2*j+1)
    let y := K*j/(j+1)
    0 < x ∧ K/3  ≤  x ∧ x < K/2 ∧ K/2  ≤  y ∧ y < K ∧
      1/x-1/y=1/K := by
  dsimp
  have hp : 0 < 2*j+1 := by linarith
  have hq : 0 < j+1 := by linarith
  refine ⟨by positivity,?_,?_,?_,?_,?_⟩
  · apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_nonneg hK.le (show 0  ≤  j-1 by linarith)]
  · apply (div_lt_iff₀ hp).mpr
    nlinarith only [hK]
  · apply (le_div_iff₀ hq).mpr
    nlinarith only [mul_nonneg hK.le (show 0  ≤  j-1 by linarith)]
  · apply (div_lt_iff₀ hq).mpr
    nlinarith only [hK]
  · have hj0 : j ≠ 0 := by linarith
    field_simp
    ring

theorem equal_increment_rational_disjoint (K i j : ℚ) (hK : 0 < K)
    (hi : 1  ≤  i) (hj : 1  ≤  j) (hne : i ≠ j) :
    let x := fun t : ℚ => K*t/(2*t+1)
    let y := fun t : ℚ => K*t/(t+1)
    x i ≠ x j ∧ y i ≠ y j ∧ x i ≠ y j ∧ y i ≠ x j := by
  dsimp
  have hix := equal_increment_rational_family K i hK hi
  have hjx := equal_increment_rational_family K j hK hj
  dsimp at hix hjx
  refine ⟨?_,?_,by linarith [hix.2.2.1,hjx.2.2.2.1],by linarith [hix.2.2.2.1,hjx.2.2.1]⟩
  · intro he
    have hi0 : 2*i+1 ≠ 0 := by linarith
    have hj0 : 2*j+1 ≠ 0 := by linarith
    field_simp at he
    apply hne
    nlinarith only [he]
  · intro he
    have hi0 : i+1 ≠ 0 := by linarith
    have hj0 : j+1 ≠ 0 := by linarith
    field_simp at he
    apply hne
    nlinarith only [he]

/-- With K divisible by the two cofactor denominators, the rational
family consists of actual integers, without any rounding. -/
theorem equal_increment_integer_family (K j : ℕ) (hK : 0 < K) (hj : 1  ≤  j)
    (hd1 : 2*j+1 ∣ K) (hd2 : j+1 ∣ K) :
    let x := (K/(2*j+1))*j
    let y := (K/(j+1))*j
    0 < x ∧ K  ≤  3*x ∧ 2*x < K ∧ K  ≤  2*y ∧ y < K ∧
      (1:ℚ)/x-1/y=1/K := by
  have hK' : 0 < (K:ℚ) := by exact_mod_cast hK
  have hj' : 1  ≤  (j:ℚ) := by exact_mod_cast hj
  have h1 : ((K/(2*j+1)*j:ℕ):ℚ)=(K:ℚ)*j/(2*j+1) := by
    have he : (((K/(2*j+1):ℕ):ℚ))*(2*(j:ℚ)+1)=K := by exact_mod_cast Nat.div_mul_cancel hd1
    push_cast
    apply (eq_div_iff (by positivity : (2*(j:ℚ)+1)≠0)).mpr
    nlinarith only [he]
  have h2 : ((K/(j+1)*j:ℕ):ℚ)=(K:ℚ)*j/(j+1) := by
    have he : (((K/(j+1):ℕ):ℚ))*((j:ℚ)+1)=K := by exact_mod_cast Nat.div_mul_cancel hd2
    push_cast
    apply (eq_div_iff (by positivity : ((j:ℚ)+1)≠0)).mpr
    nlinarith only [he]
  have hr := equal_increment_rational_family K j hK' hj'
  dsimp at hr ⊢
  rw [←h1,←h2] at hr
  obtain ⟨hpos,hlo,hlt,hmid,hhi,hmass⟩ := hr
  refine ⟨by exact_mod_cast hpos,?_,?_,?_,by exact_mod_cast hhi,hmass⟩
  · exact_mod_cast (show (K:ℚ) ≤  3*((K/(2*j+1)*j:ℕ):ℚ) by linarith)
  · exact_mod_cast (show 2*((K/(2*j+1)*j:ℕ):ℚ) < K by linarith)
  · exact_mod_cast (show (K:ℚ) ≤  2*((K/(j+1)*j:ℕ):ℚ) by linarith)

#print axioms equal_increment_rational_family
#print axioms equal_increment_rational_disjoint
#print axioms equal_increment_integer_family
end Erdos287
