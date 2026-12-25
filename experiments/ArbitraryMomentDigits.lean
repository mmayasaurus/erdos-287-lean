module
public import FlipMomentDigits
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Horner encoding of arbitrary many coefficient-times-digit terms. -/
def momentHorner (p : ℤ) : List (ℤ×ℤ) → ℤ
  | [] => 0
  | (c,d)::xs => c*d+p*momentHorner p xs

theorem horner_digits_zero (p : ℤ) (hp : 0<p) (xs : List (ℤ×ℤ))
    (hb : ∀ a∈xs, Int.gcd p a.1=1 ∧ -p<a.2 ∧ a.2<p)
    (h : p^xs.length ∣ momentHorner p xs) :
    ∀ a∈xs, a.2=0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨c,d⟩ := a
    have ha := hb (c,d) (by simp)
    obtain ⟨k,hk⟩ := h
    simp only [List.length_cons,pow_succ,momentHorner] at hk
    have hdvd : p∣c*d := by
      use p^xs.length*k-momentHorner p xs
      nlinarith [hk]
    have hd := moment_digit_zero p c d hp ha.1 ha.2.1 ha.2.2 hdvd
    have ht : p^xs.length∣momentHorner p xs := by
      use k
      apply mul_left_cancel₀ (ne_of_gt hp)
      rw [hd] at hk
      nlinarith [hk]
    intro b hb'
    rcases List.mem_cons.mp hb' with he|ht'
    · subst b; exact hd
    · exact ih (fun b hb'' => hb b (List.mem_cons_of_mem _ hb'')) ht b ht'

/-- Finite geometric inverse, Horner recursion; no primality needed. -/
def inverseHorner (p t u : ℤ) : ℕ→ℤ
  | 0 => 0
  | n+1 => u-p*t*u*inverseHorner p t u n

theorem inverseHorner_mod (p A t u : ℤ) (n : ℕ)
    (h : p^n∣A*u-1) :
    p^n∣(A+p*t)*inverseHorner p t u n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : p^n∣A*u-1 := dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) h
    obtain ⟨k,hk⟩ := ih hn
    obtain ⟨l,hl⟩ := h
    use l-t*u*k
    rw [inverseHorner,pow_succ]
    rw [pow_succ] at hl
    calc
      (A+p*t)*(u-p*t*u*inverseHorner p t u n)-1 =
        (A*u-1)-p*t*u*((A+p*t)*inverseHorner p t u n-1) := by ring
      _ = _ := by rw [hl,hk]; ring

theorem inverseHorner_expansion (p t u : ℤ) (n : ℕ) :
    inverseHorner p t u n = ∑ j∈Finset.range n, u*(-p*t*u)^j := by
  induction n with
  | zero => simp [inverseHorner]
  | succ n ih =>
    rw [inverseHorner, ih, Finset.sum_range_succ']
    rw [Finset.mul_sum]
    simp only [pow_zero,mul_one]
    have hsum : -(∑ i∈Finset.range n, p*t*u*(u*(-p*t*u)^i)) =
        ∑ k∈Finset.range n,u*(-p*t*u)^(k+1) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    linarith

/-- Polynomial moments of arbitrary order give the expansion sum. -/
theorem arbitrary_flip_sum (p u v : ℤ) (n : ℕ) (S : Finset ℕ) (t : ℕ→ℤ) :
    (∑ i∈S,(inverseHorner p (t i) u n-inverseHorner p (t i) v n)) =
    ∑ j∈Finset.range n, p^j*((-1:ℤ)^j*(u^(j+1)-v^(j+1)))*(∑ i∈S,(t i)^j) := by
  simp_rw [inverseHorner_expansion]
  simp_rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show -p*t i*u = (-1:ℤ)*p*t i*u by ring,show -p*t i*v = (-1:ℤ)*p*t i*v by ring]
  simp only [mul_pow,pow_succ]
  ring

theorem arbitrary_digits_zero (p : ℤ) (hp : 0<p) (n : ℕ)
    (c d : ℕ→ℤ)
    (hb : ∀ j<n, Int.gcd p (c j)=1 ∧ -p<d j ∧ d j<p)
    (h : p^n ∣ ∑ j∈Finset.range n,p^j*c j*d j) :
    ∀ j<n,d j=0 := by
  induction n generalizing c d with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [Finset.sum_range_succ'] at h
    have hsplit :
        (∑ j∈Finset.range n,p^(j+1)*c (j+1)*d (j+1)) =
          p*∑ j∈Finset.range n,p^j*c (j+1)*d (j+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    rw [hsplit] at h
    simp only [pow_zero,one_mul] at h
    obtain ⟨k,hk⟩ := h
    rw [pow_succ] at hk
    have hdvd : p∣c 0*d 0 := by
      use p^n*k-(∑ j∈Finset.range n,p^j*c (j+1)*d (j+1))
      nlinarith [hk]
    have hb0 := hb 0 (by omega)
    have hd0 := moment_digit_zero p (c 0) (d 0) hp hb0.1 hb0.2.1 hb0.2.2 hdvd
    have ht : p^n ∣ ∑ j∈Finset.range n,p^j*c (j+1)*d (j+1) := by
      use k
      apply mul_left_cancel₀ (ne_of_gt hp)
      rw [hd0] at hk
      nlinarith [hk]
    intro j hj
    cases j with
    | zero => exact hd0
    | succ j =>
      exact ih (fun z=>c (z+1)) (fun z=>d (z+1)) (fun z hz=>hb (z+1) (by omega)) ht j (by omega)

theorem arbitrary_target_moments (p u v : ℤ) (n : ℕ) (S : Finset ℕ) (t target : ℕ→ℤ)
    (hp : 0<p)
    (hb : ∀ j<n, Int.gcd p ((-1:ℤ)^j*(u^(j+1)-v^(j+1)))=1 ∧
       -p<(∑ i∈S,(t i)^j)-target j ∧ (∑ i∈S,(t i)^j)-target j<p)
    (h : p^n ∣ (∑ i∈S,(inverseHorner p (t i) u n-inverseHorner p (t i) v n))-
      ∑ j∈Finset.range n,p^j*((-1:ℤ)^j*(u^(j+1)-v^(j+1)))*target j) :
    ∀ j<n, (∑ i∈S,(t i)^j)=target j := by
  rw [arbitrary_flip_sum,←Finset.sum_sub_distrib] at h
  have hh : p^n ∣ ∑ j∈Finset.range n,
      p^j*((-1:ℤ)^j*(u^(j+1)-v^(j+1)))*((∑ i∈S,(t i)^j)-target j) := by
    convert h using 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  intro j hj
  exact sub_eq_zero.mp (arbitrary_digits_zero p hp n
    (fun j=>(-1:ℤ)^j*(u^(j+1)-v^(j+1))) (fun j=>(∑ i∈S,(t i)^j)-target j) hb hh j hj)

theorem arbitrary_actual_target_moments (p A u v H : ℤ) (n : ℕ) (S : Finset ℕ)
    (t U V target : ℕ→ℤ) (hp : 0<p)
    (hu : p^n∣A*u-1) (hv : p^n∣(A+1)*v-1)
    (hU : ∀ i∈S,p^n∣(A+p*t i)*U i-1)
    (hV : ∀ i∈S,p^n∣(A+1+p*t i)*V i-1)
    (hcopU : ∀ i∈S,Int.gcd (p^n) (A+p*t i)=1)
    (hcopV : ∀ i∈S,Int.gcd (p^n) (A+1+p*t i)=1)
    (hb : ∀ j<n, Int.gcd p ((-1:ℤ)^j*(u^(j+1)-v^(j+1)))=1 ∧
       -p<(∑ i∈S,(t i)^j)-target j ∧ (∑ i∈S,(t i)^j)-target j<p)
    (hs : p^n ∣ (∑ i∈S,(U i-V i))-H)
    (ht : p^n ∣ H - ∑ j∈Finset.range n,p^j*((-1:ℤ)^j*(u^(j+1)-v^(j+1)))*target j) :
    ∀ j<n,(∑ i∈S,(t i)^j)=target j := by
  have he : p^n ∣ (∑ i∈S,(U i-V i)) -
      ∑ i∈S,(inverseHorner p (t i) u n-inverseHorner p (t i) v n) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    have h1 := congruent_inverse_unique (p^n) (A+p*t i) (U i)
        (inverseHorner p (t i) u n) (hcopU i hi) (hU i hi) (inverseHorner_mod p A (t i) u n hu)
    have h2 := congruent_inverse_unique (p^n) (A+1+p*t i) (V i)
        (inverseHorner p (t i) v n) (hcopV i hi) (hV i hi) (inverseHorner_mod p (A+1) (t i) v n hv)
    convert dvd_sub h1 h2 using 1 <;> ring
  apply arbitrary_target_moments p u v n S t target hp hb
  convert dvd_add (dvd_sub hs he) ht using 1 <;> ring

#print axioms arbitrary_actual_target_moments
#print axioms arbitrary_target_moments
#print axioms inverseHorner_expansion
#print axioms arbitrary_flip_sum
#print axioms horner_digits_zero
#print axioms inverseHorner_mod
end Erdos287
