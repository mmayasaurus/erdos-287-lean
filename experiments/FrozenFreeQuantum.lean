import FrozenProductResolution
open scoped BigOperators
/-- A free denominator for a joint modulus is exactly a divisor of
the complementary denominator B = D/m. -/
theorem free_site_iff_complement (D m n : ℕ) (hD : 0<D)
    (hm : m∣D) (hn : n∣D) :
    m∣D/n ↔ n∣D/m := by
  rw [Nat.dvd_div_iff_mul_dvd hn,Nat.dvd_div_iff_mul_dvd hm,Nat.mul_comm]
#print axioms free_site_iff_complement

/-- Two distinct free denominators have reciprocal difference at
least the lattice quantum 1/B. -/
theorem free_reciprocal_quantum (B n t : ℕ) (hB : 0<B) (hn : 0<n)
    (hnt : n<t) (hdn : n∣B) (hdt : t∣B) :
    (1:ℚ)/B≤1/(n:ℚ)-1/(t:ℚ) := by
  have ht : 0<t := by omega
  obtain ⟨u,hu⟩ := hdn
  obtain ⟨v,hv⟩ := hdt
  have huv : v<u := by
    by_contra h
    have h1 := Nat.mul_le_mul_left n (show u≤v by omega)
    have hvp : 0<v := by
      by_contra hh; have : v=0 := by omega
      simp [this] at hv
      omega
    have h2 := Nat.mul_lt_mul_of_pos_right hnt hvp
    omega
  have huq : (B:ℚ)/n=u := by
    apply (div_eq_iff (by exact_mod_cast hn.ne' : (n:ℚ)≠0)).2
    exact_mod_cast (show B=u*n by simpa [Nat.mul_comm] using hu)
  have hvq : (B:ℚ)/t=v := by
    apply (div_eq_iff (by exact_mod_cast ht.ne' : (t:ℚ)≠0)).2
    exact_mod_cast (show B=v*t by simpa [Nat.mul_comm] using hv)
  have hq : (1:ℚ)≤(u:ℚ)-v := by exact_mod_cast (show (1:ℤ)≤(u:ℤ)-v by omega)
  have hbq : (0:ℚ)<B := by exact_mod_cast hB
  have he : ((1:ℚ)/n-1/t)*(B:ℚ)=(u:ℚ)-v := by
    rw [sub_mul]
    have h1 : (1:ℚ)/n*B=B/n := by ring
    have h2 : (1:ℚ)/t*B=B/t := by ring
    rw [h1,h2,huq,hvq]
  apply (div_le_iff₀ hbq).2
  rw [he]
  exact hq
#print axioms free_reciprocal_quantum

/-- The complementary denominator is large enough to contain two
nearby free sites only if their spacing absorbs the lcm constraint. -/
theorem free_pair_spacing (B n t : ℕ) (hB : 0<B) (hn : 0<n)
    (hnt : n<t) (hdn : n∣B) (hdt : t∣B) :
    n*t≤B*(t-n) := by
  have ht : 0<t := by omega
  have h := free_reciprocal_quantum B n t hB hn hnt hdn hdt
  have hbq : (B:ℚ)≠0 := by exact_mod_cast hB.ne'
  have hnq : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  have htq : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have hp : (0:ℚ)<(B:ℚ)*n*t := by positivity
  have hmul := mul_le_mul_of_nonneg_right h hp.le
  have h1 : (1:ℚ)/B*((B:ℚ)*n*t)=(n:ℚ)*t := by field_simp
  have h2 : ((1:ℚ)/n-1/t)*((B:ℚ)*n*t)=(B:ℚ)*((t:ℚ)-n) := by field_simp <;> ring
  rw [h1,h2] at hmul
  exact_mod_cast (show (n:ℚ)*t≤(B:ℚ)*((t-n:ℕ):ℚ) by rw [Nat.cast_sub hnt.le];exact hmul)
#print axioms free_pair_spacing

/-- No adjacent free sites when the complementary denominator
cannot cover their product. -/
theorem free_no_adjacent (B a n : ℕ) (hB : 0<B) (ha : 0<a)
    (han : a≤n) (hsmall : B<a*(a+1)) (hn : n∣B) :
    ¬ n+1∣B := by
  intro ht
  have h := free_pair_spacing B n (n+1) hB (ha.trans_le han) (by omega) hn ht
  have he : n+1-n=1 := by omega
  rw [he,Nat.mul_one] at h
  exact (not_le_of_gt hsmall) ((Nat.mul_le_mul han (by omega : a+1≤n+1)).trans h)
#print axioms free_no_adjacent
