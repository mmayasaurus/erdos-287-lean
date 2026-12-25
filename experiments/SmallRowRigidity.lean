import Mathlib.Tactic
import Mathlib.Data.Int.GCD
open scoped BigOperators
namespace SmallRowRigidity

/-- If the two positive cofactors are distinct and their sum is less
than p, no nonzero signed sum of the two inverses can vanish mod p. -/
theorem two_signed_inverse_rigid (p c d u v a b : ℤ)
    (hp : 0<p) (hc : 0<c) (hd : 0<d) (hcd : c≠d) (hsize : c+d<p)
    (hu : p∣c*u-1) (hv : p∣d*v-1)
    (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1)
    (h : p∣a*u+b*v) : a=0 ∧ b=0 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := hu
  obtain ⟨m,hm⟩ := hv
  have hdiv : p∣a*d+b*c := by
    use c*d*k-a*d*l-b*c*m
    calc
      a*d+b*c = c*d*(a*u+b*v)-a*d*(c*u-1)-b*c*(d*v-1) := by ring
      _ = _ := by rw [hk,hl,hm]; ring
  have hlow : -p < a*d+b*c := by
    nlinarith [mul_nonneg (show 0≤a+1 by omega) hd.le, mul_nonneg (show 0≤b+1 by omega) hc.le]
  have hhigh : a*d+b*c < p := by
    nlinarith [mul_nonneg (show 0≤1-a by omega) hd.le, mul_nonneg (show 0≤1-b by omega) hc.le]
  obtain ⟨z,hz⟩ := hdiv
  have hz0 : z=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · nlinarith [mul_le_mul_of_nonneg_left (show z≤-1 by omega) hp.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1≤z by omega) hp.le]
  rw [hz0,mul_zero] at hz
  obtain ⟨hal,hah⟩ := ha
  obtain ⟨hbl,hbh⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all <;> omega

/-- Uniqueness for a two-variable binary row. Signs of the two inverse
coefficients are absorbed by relabeling the corresponding bit. -/
theorem two_bit_row_unique (p c d u v T a b a' b' : ℤ)
    (hp : 0<p) (hc : 0<c) (hd : 0<d) (hcd : c≠d) (hsize : c+d<p)
    (hu : p∣c*u-1) (hv : p∣d*v-1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (ha' : 0≤a' ∧ a'≤1) (hb' : 0≤b' ∧ b'≤1)
    (h : p∣a*u+b*v-T) (h' : p∣a'*u+b'*v-T) : a=a' ∧ b=b' := by
  have hh : p∣(a-a')*u+(b-b')*v := by
    convert dvd_sub h h' using 1 <;> ring
  obtain ⟨h1,h2⟩ := two_signed_inverse_rigid p c d u v (a-a') (b-b')
    hp hc hd hcd hsize hu hv (by omega) (by omega) hh
  omega

/-- Cutoff p²>2M guarantees the two-cofactor size condition. -/
theorem large_prime_cofactors (p M c d : ℕ)
    (hp : 0<p) (h : 2*M < p^2) (hc : p*c≤M) (hd : p*d≤M) : c+d<p := by
  by_contra! h'
  have hh := Nat.mul_le_mul_left p h'
  nlinarith

theorem one_signed_inverse_rigid (p c u a : ℤ) (hp : 0<p) (hc : 0<c)
    (hsize : c<p) (hu : p∣c*u-1) (ha : -1≤a ∧ a≤1) (h : p∣a*u) : a=0 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := hu
  have hd : p∣a := by
    use c*k-a*l
    calc
      a=c*(a*u)-a*(c*u-1) := by ring
      _=_ := by rw [hk,hl]; ring
  obtain ⟨z,hz⟩ := hd
  have hpl : 1<p := by omega
  by_contra hn
  have hz0 : z≠0 := by intro he; simp [he] at hz; contradiction
  rcases lt_or_gt_of_ne hz0 with hlt|hgt
  · nlinarith [mul_le_mul_of_nonneg_left (show z≤-1 by omega) hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1≤z by omega) hp.le]

/-- Every touched large-prime row in a difference of two compatible
assignments has at least three nonzero changed choices. -/
theorem row_difference_support {ι : Type*} (S : Finset ι) (p : ℤ)
    (c u a : ι→ℤ) (hp : 0<p)
    (hn : S.Nonempty)
    (hc : ∀ i∈S,0<c i ∧ c i<p)
    (hpair : ∀ i∈S,∀ j∈S,i≠j → c i≠c j ∧ c i+c j<p)
    (hu : ∀ i∈S,p∣c i*u i-1)
    (ha : ∀ i∈S,(-1≤a i ∧ a i≤1) ∧ a i≠0)
    (h : p∣∑ i∈S,a i*u i) : 3≤S.card := by
  classical
  have hc0 := Finset.card_pos.mpr hn
  by_contra! hs
  have hcases : S.card=1 ∨ S.card=2 := by omega
  rcases hcases with h1|h2
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.mem_singleton, forall_eq, Finset.sum_singleton] at hc hu ha h
    exact ha.2 (one_signed_inverse_rigid p (c i) (u i) (a i) hp hc.1 hc.2 hu ha.1 h)
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h2
    have hi : i∈({i,j}:Finset ι) := by simp
    have hj : j∈({i,j}:Finset ι) := by simp
    have hh:=hpair i hi j hj hij
    simp [hij] at h
    exact (ha i hi).2 (two_signed_inverse_rigid p (c i) (c j) (u i) (u j) (a i) (a j)
      hp (hc i hi).1 (hc j hj).1 hh.1 hh.2 (hu i hi) (hu j hj) (ha i hi).1 (ha j hj).1 h).1

#print axioms row_difference_support
#print axioms two_signed_inverse_rigid
#print axioms two_bit_row_unique
#print axioms large_prime_cofactors
end SmallRowRigidity
