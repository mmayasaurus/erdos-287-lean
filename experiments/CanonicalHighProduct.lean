import CanonicalHighInterpolation
open scoped BigOperators
namespace Erdos287

/-- The quotient LCM(M)/LCM(X) contains exactly the canonical
high-prime powers. Equality modulo every canonical row is equivalent
to equality modulo the entire quotient. -/
theorem canonical_high_product_iff (M X u v:ℕ) (hX:X≤M) :
    u≡v [MOD Nat.lcmUpto M/Nat.lcmUpto X] ↔
      ∀ p∈canonicalHighPrimes M X,u≡v [MOD p^(canonicalHighDepth M X p)] := by
  classical
  let K:=Nat.lcmUpto M/Nat.lcmUpto X
  have hdiv:Nat.lcmUpto X∣Nat.lcmUpto M:=Nat.lcmUpto_dvd_lcmUpto hX
  have hK:K≠0:= (Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hdiv) (Nat.lcmUpto_pos X)).ne'
  have hfact : ∀ p,p.Prime→K.factorization p=canonicalHighDepth M X p := by
    intro p hp
    dsimp [K,canonicalHighDepth]
    rw [Nat.factorization_div hdiv]
    simp [Nat.factorization_lcmUpto _ hp]
  constructor
  · intro h p hp
    have hprime := (Finset.mem_filter.mp hp).2.1
    apply Nat.ModEq.of_dvd _ h
    apply (hprime.pow_dvd_iff_le_factorization hK).2
    rw [hfact p hprime]
  · intro h
    have hh : ∀ p k:ℕ,p.Prime→p^k∣K→u≡v [MOD p^k] := by
      intro p k hp hk
      have hle := (hp.pow_dvd_iff_le_factorization hK).mp hk
      rw [hfact p hp] at hle
      by_cases hzero:k=0
      · subst k; simp [Nat.ModEq,Nat.mod_one]
      have hpos:0<k:=Nat.pos_of_ne_zero hzero
      have hlog:Nat.log p X<Nat.log p M := by dsimp [canonicalHighDepth] at hle; omega
      have hpM:p≤M := by
        have hh : 1≤Nat.log p M := by omega
        simpa using Nat.pow_le_of_le_log (b:=p) (x:=1) (y:=M) (by
          intro he; subst M; simp at hlog) hh
      have hpR:p∈canonicalHighPrimes M X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hpM⟩,hp,hlog⟩
      exact Nat.ModEq.of_dvd (pow_dvd_pow _ hle) (h p hpR)
    rcases le_total u v with huv|hvu
    · apply (Nat.modEq_iff_dvd' huv).2
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
      intro p k hp hk
      exact (Nat.modEq_iff_dvd' huv).mp (hh p k hp hk)
    · symm
      apply (Nat.modEq_iff_dvd' hvu).2
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
      intro p k hp hk
      exact (Nat.modEq_iff_dvd' hvu).mp (hh p k hp hk).symm
#print axioms canonical_high_product_iff
end Erdos287
