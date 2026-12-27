import MixedTriplePhaseOrder
namespace Erdos287

/-- Two ordered contacts between distinct rows force the sum of their
cofactors to equal the other prime, as long as all cofactors are small. -/
theorem double_contact_cofactor_sum (p q a b c d : ℕ)
    (ha:0<a) (hac:a<c) (hc:c<q)
    (h1:adjacentSites (p*a) (q*b))
    (h2:adjacentSites (p*c) (q*d)) : a+c=q := by
  have hq:0<q := by omega
  have hdvd_zero : ∀ n:ℤ, (q:ℤ) ∣ n → -(q:ℤ)<n → n<(q:ℤ) → n=0 := by
    intro n hn hl hr
    obtain ⟨k,hk⟩:=hn
    by_contra hne
    have hkne:k≠0 := by intro h; simp [h] at hk; exact hne hk
    rcases lt_or_gt_of_ne hkne with h|h
    · have : k≤ -1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℤ)≤q by positivity)]
    · have : 1≤k := by omega
      nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℤ)≤q by positivity)]
  have hs : (q:ℤ) ∣ (a:ℤ)+c → a+c=q := by
    intro hd
    have h : (q:ℤ) ∣ (a:ℤ)+c-q := dvd_sub hd (dvd_refl _)
    have hz := hdvd_zero _ h (by omega) (by omega)
    omega
  have hdiff : ¬ (q:ℤ) ∣ (c:ℤ)-a := by
    intro hd
    have hz:=hdvd_zero _ hd (by omega) (by omega)
    omega
  unfold adjacentSites at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exfalso
    apply hdiff
    refine ⟨(c:ℤ)*b-(a:ℤ)*d,?_⟩
    nlinarith [congrArg (fun x:ℤ=>x*c) (show (p:ℤ)*a+1=q*b by exact_mod_cast h1),
      congrArg (fun x:ℤ=>x*a) (show (p:ℤ)*c+1=q*d by exact_mod_cast h2)]
  · apply hs
    refine ⟨(c:ℤ)*b-(a:ℤ)*d,?_⟩
    nlinarith [congrArg (fun x:ℤ=>x*c) (show (p:ℤ)*a+1=q*b by exact_mod_cast h1),
      congrArg (fun x:ℤ=>x*a) (show (p:ℤ)*c=q*d+1 by exact_mod_cast h2.symm)]
  · apply hs
    refine ⟨(a:ℤ)*d-(c:ℤ)*b,?_⟩
    nlinarith [congrArg (fun x:ℤ=>x*c) (show (p:ℤ)*a=q*b+1 by exact_mod_cast h1.symm),
      congrArg (fun x:ℤ=>x*a) (show (p:ℤ)*c+1=q*d by exact_mod_cast h2)]
  · exfalso
    apply hdiff
    refine ⟨(a:ℤ)*d-(c:ℤ)*b,?_⟩
    nlinarith [congrArg (fun x:ℤ=>x*c) (show (p:ℤ)*a=q*b+1 by exact_mod_cast h1.symm),
      congrArg (fun x:ℤ=>x*a) (show (p:ℤ)*c=q*d+1 by exact_mod_cast h2.symm)]

theorem harmonic_prime_sum_impossible (q a c e:ℕ)
    (hq:q.Prime) (ha:0<a) (hac:a<c) (he:e<q) (hne:c≠e)
    (hs:a+c=q) (hh:e*(c-a)=a*c) : False := by
  have hd : c-a=1 := by
    by_contra hn
    obtain ⟨r,hr,hrd⟩:=Nat.exists_prime_and_dvd hn
    have hprod:r∣a*c := by
      obtain ⟨k,hk⟩:=hrd
      refine ⟨e*k,?_⟩
      rw [←hh,hk];ring
    have hboth:r∣a ∧ r∣c := by
      rcases hr.dvd_mul.mp hprod with h|h
      · exact ⟨h, by have hh := dvd_add h hrd; convert hh using 1 <;> omega⟩
      · exact ⟨by have hh:=Nat.dvd_sub h hrd; convert hh using 1 <;> omega, h⟩
    have hrq:r∣q := by rw [←hs]; exact dvd_add hboth.1 hboth.2
    have hre:r=q := (Nat.dvd_prime hq).mp hrq |>.resolve_left hr.ne_one
    have hrle:=Nat.le_of_dvd (show 0<c-a by omega) hrd
    omega
  have hce:c=a+1 := by omega
  have hEa:e=a*c := by simpa [hd] using hh
  have hsmall:a<2 := by
    by_contra hn
    have htwo:2≤a := by omega
    nlinarith [Nat.mul_le_mul_right a htwo]
  have : a=1 := by omega
  subst a
  omega

/-- A mixed harmonic two-block dependency cycle would require two
adjacent cross-row contacts. This prohibits such a pair at high primes.
The second partner in the other row need not itself obey a harmonic identity. -/
theorem high_triple_double_contact_impossible (p q M a b c d e:ℕ)
    (hp:0<p) (hq:q.Prime) (hhigh:M<p*q)
    (ha:0<a) (hac:a<c) (hc:p*c≤M) (he:p*e≤M) (hne:c≠e)
    (hh:e*(c-a)=a*c)
    (h1:adjacentSites (p*a) (q*b))
    (h2:adjacentSites (p*c) (q*d)) : False := by
  have hcq:c<q:=by
    by_contra h
    have := Nat.mul_le_mul_left p (show q≤c by omega)
    omega
  have heq:e<q:=by
    by_contra h
    have := Nat.mul_le_mul_left p (show q≤e by omega)
    omega
  exact harmonic_prime_sum_impossible q a c e hq ha hac heq hne
    (double_contact_cofactor_sum p q a b c d ha hac hcq h1 h2) hh

/-- Formulation directly in reciprocal masses; the third cofactor is
also a distinct larger partner. -/
theorem high_neutral_triple_no_double_contact (p q M a b c d e:ℕ)
    (hp:0<p) (hq:q.Prime) (hhigh:M<p*q)
    (ha:0<a) (hac:a<c) (hae:a<e) (hc:p*c≤M) (he:p*e≤M) (hne:c≠e)
    (hh:(1:ℚ)/a=1/c+1/e)
    (h1:adjacentSites (p*a) (q*b))
    (h2:adjacentSites (p*c) (q*d)) : False := by
  have hqa:(a:ℚ)≠0 := by positivity
  have hqc:(c:ℚ)≠0 := by exact_mod_cast (show c≠0 by omega)
  have hqe:(e:ℚ)≠0 := by exact_mod_cast (show e≠0 by omega)
  field_simp at hh
  have heq:(e:ℚ)*((c:ℚ)-a)=a*c := by linarith
  have hcast:(e:ℚ)*((c-a:ℕ):ℚ)=(a:ℚ)*c := by
    rw [Nat.cast_sub hac.le]; exact heq
  exact high_triple_double_contact_impossible p q M a b c d e hp hq hhigh ha hac hc he hne
    (by exact_mod_cast hcast) h1 h2

#print axioms high_triple_double_contact_impossible
#print axioms high_neutral_triple_no_double_contact
end Erdos287
