import ReciprocalEntropySmooth
import FrozenSupportActual
open scoped BigOperators
namespace Erdos287

/-- The smooth-part grid is the ordinary universal LCM with all
    prime factors above the threshold removed. For small primes it
    has exactly the same exponent (the highest power itself is smooth). -/
theorem smooth_lcm_factorization (K Y p e : ℕ) (hp : p.Prime)
    (hlo : p^e≤K) (hhi : K<p^(e+1)) :
    ((smoothSites K Y).lcm id).factorization p = if p≤Y then e else 0 := by
  classical
  let V := smoothSites K Y
  let D := V.lcm id
  have hV : V⊆Finset.Icc 1 K := Finset.filter_subset _ _
  have hn : ∀ n∈V,n≠0 := by
    intro n hn
    have hh := (Finset.mem_Icc.mp (hV hn)).1
    omega
  have hD : D≠0 := by
    dsimp [D]
    rw [Finset.lcm_eq_zero_iff]
    push_neg
    simpa using hn
  have hup : D.factorization p≤e := by
    rw [←universal_lcm_factorization K p e hp hlo hhi]
    apply (Nat.factorization_le_iff_dvd hD (by simp [Finset.lcm_eq_zero_iff])).mpr
    apply Finset.lcm_dvd
    intro n hn
    exact Finset.dvd_lcm (f:=id) (hV hn)
  by_cases hy:p≤Y
  · rw [if_pos hy]
    apply le_antisymm hup
    apply (hp.pow_dvd_iff_le_factorization hD).mp
    have hpV : p^e∈V := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos,hlo⟩,?_⟩
      intro q hq
      have hqp := Nat.dvd_of_mem_primeFactors hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqp' : q∣p := hqprime.dvd_of_dvd_pow hqp
      have heq : q=p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp'
      simpa [heq] using hy
    exact Finset.dvd_lcm (f:=id) hpV
  · rw [if_neg hy]
    apply Nat.eq_zero_of_le_zero
    change (V.lcm id).factorization p ≤ 0
    rw [Finset.factorization_lcm (f:=id) hn]
    apply Finset.sup_le
    intro n hnV
    have hnp : ¬p∣n := by
      intro hdiv
      have hpN : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hdiv,hn n hnV⟩
      exact hy ((Finset.mem_filter.mp hnV).2 p hpN)
    change n.factorization p ≤ 0
    rw [Nat.factorization_eq_zero_of_not_dvd hnp]

#print axioms smooth_lcm_factorization
end Erdos287
