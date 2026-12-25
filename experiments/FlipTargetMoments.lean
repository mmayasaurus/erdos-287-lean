module
public import FlipMomentDigits
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- The integer encoding of a prescribed triple of target moments. -/
def momentTarget (p u v r m n : ℤ) : ℤ :=
  (u-v)*r+p*(v^2-u^2)*m+p^2*(u^3-v^3)*n

theorem target_moments (p u v r m n : ℤ) (S : Finset ℕ) (t : ℕ → ℤ)
    (hp : 0<p) (hc0 : Int.gcd p (u-v)=1)
    (hc1 : Int.gcd p (v^2-u^2)=1) (hc2 : Int.gcd p (u^3-v^3)=1)
    (h0 : -p<((S.card:ℤ)-r)∧((S.card:ℤ)-r)<p)
    (h1 : -p<(∑ i∈S,t i)-m∧(∑ i∈S,t i)-m<p)
    (h2 : -p<(∑ i∈S,t i^2)-n∧(∑ i∈S,t i^2)-n<p)
    (h : p^3∣(∑ i∈S,flipExpansion p u v (t i))-momentTarget p u v r m n) :
    (S.card:ℤ)=r ∧ (∑ i∈S,t i)=m ∧ (∑ i∈S,t i^2)=n := by
  rw [flipExpansion_sum,momentTarget] at h
  have he : (u-v)*((S.card:ℤ)-r)+p*(v^2-u^2)*((∑ i∈S,t i)-m)+
      p^2*(u^3-v^3)*((∑ i∈S,t i^2)-n) =
      ((u-v)*S.card+p*(v^2-u^2)*(∑ i∈S,t i)+p^2*(u^3-v^3)*(∑ i∈S,t i^2))-
      ((u-v)*r+p*(v^2-u^2)*m+p^2*(u^3-v^3)*n) := by ring
  rw [←he] at h
  obtain ⟨hd0,hd1,hd2⟩ := three_moment_digits p (u-v) (v^2-u^2) (u^3-v^3) _ _ _ hp hc0 hc1 hc2 h0 h1 h2 h
  exact ⟨sub_eq_zero.mp hd0,sub_eq_zero.mp hd1,sub_eq_zero.mp hd2⟩

/-- A required target residue, not necessarily realized by another subset,
determines the actual moments. -/
theorem actual_target_moments (p A u v H r m n : ℤ) (S : Finset ℕ) (t U V : ℕ→ℤ)
    (hp : 0<p) (hc0 : Int.gcd p (u-v)=1)
    (hc1 : Int.gcd p (v^2-u^2)=1) (hc2 : Int.gcd p (u^3-v^3)=1)
    (hu : p^3∣A*u-1) (hv : p^3∣(A+1)*v-1)
    (hU : ∀ i∈S,p^3∣(A+p*t i)*U i-1) (hV : ∀ i∈S,p^3∣(A+1+p*t i)*V i-1)
    (hcopU : ∀ i∈S,Int.gcd (p^3) (A+p*t i)=1)
    (hcopV : ∀ i∈S,Int.gcd (p^3) (A+1+p*t i)=1)
    (h0 : -p<((S.card:ℤ)-r)∧((S.card:ℤ)-r)<p)
    (h1 : -p<(∑ i∈S,t i)-m∧(∑ i∈S,t i)-m<p)
    (h2 : -p<(∑ i∈S,t i^2)-n∧(∑ i∈S,t i^2)-n<p)
    (hs : p^3∣(∑ i∈S,(U i-V i))-H)
    (ht : p^3∣H-momentTarget p u v r m n) :
    (S.card:ℤ)=r ∧ (∑ i∈S,t i)=m ∧ (∑ i∈S,t i^2)=n := by
  have hE := flip_site_sum_expansion p A u v S t U V hu hv hU hV hcopU hcopV
  apply target_moments p u v r m n S t hp hc0 hc1 hc2 h0 h1 h2
  convert dvd_add (dvd_sub hs hE) ht using 1 <;> ring

/-- If a target requires two selected indices, its discriminant must be a square. -/
theorem pair_target_square (S : Finset ℕ) (t : ℕ→ℤ) (m n : ℤ)
    (hc : S.card=2) (hm : ∑ i∈S,t i=m) (hn : ∑ i∈S,t i^2=n) :
    ∃ d : ℤ, d^2=2*n-m^2 := by
  obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp hc
  subst S
  simp [hab] at hm hn
  use t a-t b
  rw [←hm,←hn]; ring

/-- Pairwise squared distances encode the variance exactly. -/
theorem pair_variance_identity (S : Finset ℕ) (t : ℕ→ℤ) :
    (∑ i∈S, ∑ j∈S,(t i-t j)^2) =
      2*((S.card:ℤ)*(∑ i∈S,t i^2)-(∑ i∈S,t i)^2) := by
  have hinner (i : ℕ) : (∑ j∈S,(t i-t j)^2) =
      (S.card:ℤ)*t i^2 - 2*t i*(∑ j∈S,t j) + ∑ j∈S,t j^2 := by
    simp only [sub_sq, Finset.sum_add_distrib,Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul]
    rw [←Finset.mul_sum]
  simp_rw [hinner,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [←Finset.mul_sum, ←Finset.sum_mul]
  have hlin : (∑ i∈S, 2*t i) = 2*∑ i∈S,t i := by rw [Finset.mul_sum]
  rw [hlin]
  ring

theorem target_variance_nonnegative (S : Finset ℕ) (t : ℕ→ℤ) (r m n : ℤ)
    (hc : (S.card:ℤ)=r) (hm : ∑ i∈S,t i=m) (hn : ∑ i∈S,t i^2=n) :
    0 ≤ r*n-m^2 := by
  have h : 0 ≤ ∑ i∈S, ∑ j∈S,(t i-t j)^2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => sq_nonneg _
  rw [pair_variance_identity,hc,hm,hn] at h
  linarith

theorem index_sum (r : ℕ) :
    2*(∑ i ∈ Finset.range r,(i:ℤ)) = (r:ℤ)*((r:ℤ)-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

theorem index_sq_sum (r : ℕ) :
    6*(∑ i ∈ Finset.range r,(i:ℤ)^2) = (r:ℤ)*((r:ℤ)-1)*(2*(r:ℤ)-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

/-- Distinct sorted indices with unit spacing have a strictly stronger variance bound. -/
theorem sorted_index_variance (r : ℕ) (t : ℕ→ℤ)
    (hgap : ∀ i j, i<j → j<r → (j:ℤ)-i ≤ t j-t i) :
    12*((r:ℤ)*(∑ i∈Finset.range r,t i^2)-(∑ i∈Finset.range r,t i)^2) ≥
      (r:ℤ)^2*((r:ℤ)^2-1) := by
  have hh : (∑ i∈Finset.range r,∑ j∈Finset.range r,((i:ℤ)-j)^2) ≤
      ∑ i∈Finset.range r,∑ j∈Finset.range r,(t i-t j)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    rcases lt_trichotomy i j with hij|hij|hij
    · have hv := hgap i j hij (Finset.mem_range.mp hj)
      have hz : 0 ≤ (j:ℤ)-i := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ t j-t i+((j:ℤ)-i) by linarith)]
    · subst j; simp
    · have hv := hgap j i hij (Finset.mem_range.mp hi)
      have hz : 0 ≤ (i:ℤ)-j := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ t i-t j+((i:ℤ)-j) by linarith)]
  rw [pair_variance_identity,pair_variance_identity] at hh
  simp only [Finset.card_range] at hh
  have h1 := index_sum r
  have h2 := index_sq_sum r
  have h3 := congrArg (fun a : ℤ => a^2) h1
  have h4 := congrArg (fun a : ℤ => (r:ℤ)*a) h2
  nlinarith [h3,h4]

#print axioms actual_target_moments
#print axioms pair_target_square
#print axioms target_variance_nonnegative
#print axioms sorted_index_variance
end Erdos287
