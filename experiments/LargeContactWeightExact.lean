import ContactProductFactorization
open scoped BigOperators
namespace Erdos287

noncomputable def highLogWeight (Y n : ℕ) : ℝ :=
    ∑ p∈n.primeFactors.filter (fun p=>Y≤p),(n.factorization p:ℝ)*Real.log p

/-- If a prime above the square-root threshold divides n, the high
    weight is exactly its log, otherwise there is no high weight. -/
theorem high_log_weight_value (Y n p M : ℕ)
    (hY : M<Y*Y) (hn:0<n) (hnM:n≤M)
    (hp:p.Prime) (hpY:Y≤p) (hpd:p∣n) :
    highLogWeight Y n=Real.log p := by
  classical
  have hpM : M<p*p := hY.trans_le (Nat.mul_le_mul hpY hpY)
  have hpow : n<p^2 := by simpa [pow_two] using hnM.trans_lt hpM
  have he : n.factorization p=1 := by
    have h1 := (hp.dvd_iff_one_le_factorization hn.ne').mp hpd
    by_contra hne
    have h2 : 2≤n.factorization p := by omega
    have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr h2
    have hh := Nat.le_of_dvd hn hd
    omega
  have hset : n.primeFactors.filter (fun q=>Y≤q)={p} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hq,hqY⟩
      exact large_factor_unique M Y n q p hY hn hnM
        (Nat.prime_of_mem_primeFactors hq) hp hqY hpY (Nat.dvd_of_mem_primeFactors hq) hpd
    · intro h
      subst q
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hn.ne'⟩,hpY⟩
  rw [highLogWeight,hset,Finset.sum_singleton,he]
  simp

theorem high_log_weight_zero (Y n : ℕ)
    (h : ∀ p∈n.primeFactors,p<Y) :
    highLogWeight Y n=0 := by
  classical
  have he : n.primeFactors.filter (fun p=>Y≤p)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (not_le_of_gt (h p (Finset.mem_filter.mp hp).1)) (Finset.mem_filter.mp hp).2
  simp [highLogWeight,he]

#print axioms high_log_weight_value
#print axioms high_log_weight_zero
end Erdos287
