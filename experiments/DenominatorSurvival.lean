module
public import ExceptionCounting
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace Erdos287

theorem denom_positive (xs : List Nat) (h : ∀ d∈xs,0<d) : 0<denom xs := by
  induction xs with
  | nil => decide
  | cons d tail ih =>
    exact Nat.mul_pos (h d (by simp)) (ih (fun x hx=>h x (by simp [hx])))

theorem prime_not_dvd_denom (p : Nat) (xs : List Nat) (hp : p.Prime)
    (h : ∀ d∈xs,¬p∣d) : ¬p∣denom xs := by
  induction xs with
  | nil => exact hp.ne_one ∘ Nat.dvd_one.mp
  | cons d tail ih =>
    change ¬p∣d*denom tail
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact h d (by simp) hd
    · exact ih (fun x hx=>h x (by simp [hx])) hd

/-- A unique multiple of p in the list forces a nonzero numerator modulo
    p and hence the prime survives passage to reduced denominator. -/
theorem unique_prime_numerator (p : Nat) (xs : List Nat) (hp : p.Prime)
    (d : Nat) (hd : d∈xs) (hpd : p∣d) (hnd : xs.Nodup)
    (hu : ∀ e∈xs,p∣e→e=d) :
    ¬p∣numer xs ∧ p∣denom xs := by
  induction xs with
  | nil => simp at hd
  | cons a tail ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hd with h|h
    · subst a
      have htail : ∀ e∈tail,¬p∣e := by
        intro e he hpe
        have heq := hu e (by simp [he]) hpe
        exact ha (heq ▸ he)
      have hn := prime_not_dvd_denom p tail hp htail
      constructor
      · intro h
        change p∣denom tail + d*numer tail at h
        have hmul := Nat.dvd_mul_right_of_dvd hpd (numer tail)
        exact hn ((Nat.dvd_add_iff_left hmul).mpr h)
      · exact Nat.dvd_mul_right_of_dvd hpd _
    · have hna : ¬p∣a := by
        intro hpa
        have heq := hu a (by simp) hpa
        exact ha (by simpa [heq] using h)
      have ht' := ih h ht (fun e he hpe=>hu e (by simp [he]) hpe)
      constructor
      · intro hnum
        change p∣denom tail + a*numer tail at hnum
        have hma := (Nat.dvd_add_iff_right ht'.2).mpr hnum
        exact (hp.dvd_mul.mp hma).elim hna ht'.1
      · exact Nat.dvd_mul_left_of_dvd ht'.2 a

def reducedDenom (xs : List Nat) : Nat := denom xs / Nat.gcd (numer xs) (denom xs)

theorem unique_prime_survives (p : Nat) (xs : List Nat) (hp : p.Prime)
    (d : Nat) (hd : d∈xs) (hpd : p∣d) (hnd : xs.Nodup)
    (hu : ∀ e∈xs,p∣e→e=d) :
    p∣reducedDenom xs := by
  obtain ⟨hn,hdv⟩ := unique_prime_numerator p xs hp d hd hpd hnd hu
  have hg : Nat.gcd (numer xs) (denom xs) ∣ denom xs := Nat.gcd_dvd_right _ _
  have he : denom xs = (Nat.gcd (numer xs) (denom xs)) * reducedDenom xs := by
    unfold reducedDenom
    exact (Nat.mul_div_cancel' hg).symm
  rw [he] at hdv
  rcases hp.dvd_mul.mp hdv with h|h
  · exact (hn (h.trans (Nat.gcd_dvd_left _ _))).elim
  · exact h

theorem large_prime_survives (p M : Nat) (xs : List Nat) (hp : p.Prime)
    (hm : M<2*p) (hmem : p∈xs) (hnd : xs.Nodup)
    (hpos : ∀ d∈xs,0<d) (hmax : ∀ d∈xs,d≤M) :
    p∣reducedDenom xs := by
  apply unique_prime_survives p xs hp p hmem dvd_rfl hnd
  intro e he he'
  obtain ⟨k,rfl⟩ := he'
  have hk : 0<k := by
    by_contra! h
    have h0 : k=0 := by omega
    simp [h0] at he
    exact (Nat.lt_irrefl 0 (hpos 0 he))
  have hh := hmax _ he
  have hk1 : k=1 := by
    by_contra! h
    have hm' : p*2≤p*k := Nat.mul_le_mul_left _ (by omega)
    omega
  simp [hk1]

#print axioms unique_prime_numerator
#print axioms unique_prime_survives
#print axioms large_prime_survives
end Erdos287
