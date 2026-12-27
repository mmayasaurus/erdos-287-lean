import ActualSparseRows
open scoped BigOperators
namespace Erdos287
/-- A prime-power row with a single possible carrier must be
empty when the total reciprocal mass is an integer. -/
theorem single_power_carrier_absent (S:Finset ℕ) (M p e:ℕ)
    (hp:p.Prime) (he:0<e) (hM:M<2*p^e)
    (hS:∀ n∈S,0<n∧n≤M) (hs:(gridMass S).den=1):
    p^e∉S := by
  intro hn
  have hocc:=actual_positive_occupancy_lower S M p e 1 1 hp he hS
    (by
      intro h
      have hh:=Nat.le_of_dvd (by decide) h
      have hlt:1<p^e:=one_lt_pow₀ hp.one_lt he.ne'
      omega) (by simp [hs]) (by decide) (by simp; exact hp.one_lt)
    ⟨p^e,hn,dvd_rfl⟩
  have hsub:maxPowerCofactors S p e⊆({1}:Finset ℕ):=by
    intro j hj
    have he':=hS _ ((max_power_cofactor_carrier S p e j hp).mp hj)
    have hj0:0<j:=by
      by_contra! hz
      have :j=0:=by omega
      simp [this] at he'
    have hpos:0<p^e:=pow_pos hp.pos _
    have hj1:j=1:=by
      by_contra! hh
      have hj2:2≤j:=by omega
      nlinarith [Nat.mul_le_mul_left (p^e) hj2]
    simp [hj1]
  have hc:=Finset.card_le_card hsub
  simp at hc
  omega

/-- The even site 2^floor(log₂ M) is necessarily omitted if it
lies in the interval. Consequently an odd-only omission mask
cannot satisfy the top dyadic residue. -/
theorem dyadic_even_carrier_forced_omission (S:Finset ℕ) (M e:ℕ)
    (he:0<e) (hM:M<2*2^e)
    (hS:∀ n∈S,0<n∧n≤M) (hs:(gridMass S).den=1):
    2^e∉S := single_power_carrier_absent S M 2 e Nat.prime_two he hM hS hs

theorem all_even_backbone_impossible (S:Finset ℕ) (a M e:ℕ)
    (he:0<e) (ha:a≤2^e) (hu:2^e≤M) (hM:M<2*2^e)
    (hS:∀ n∈S,0<n∧n≤M) (hs:(gridMass S).den=1)
    (hall:∀ d,a≤d→d≤M→d%2=0→d∈S):False := by
  have hmod:2^e%2=0:=Nat.mod_eq_zero_of_dvd (by
    have hh:2^1∣(2:ℕ)^e:=pow_dvd_pow 2 (by omega)
    simpa using hh)
  exact dyadic_even_carrier_forced_omission S M e he hM hS hs (hall _ ha hu hmod)

theorem top_two_prime_carriers_absent (S:Finset ℕ) (M p:ℕ)
    (hp:p.Prime) (hp3:4<p) (hM:M<3*p)
    (hS:∀ n∈S,0<n∧n≤M) (hs:(gridMass S).den=1):
    ∀ d∈S,¬p∣d := by
  intro d hd hn
  have hH:M/p≤2:=by
    apply (Nat.div_lt_iff_lt_mul hp.pos).2 at hM
    omega
  have hocc:=actual_positive_occupancy_lower S M p 1 1 2 hp (by decide) hS
    (by simpa using hp.ne_one) (by simp [hs]) (by decide)
    (by simp; omega) ⟨d,hd,by simpa using hn⟩
  have hsub:maxPowerCofactors S p 1⊆({1,2}:Finset ℕ):=by
    intro j hj
    have he':=hS _ ((max_power_cofactor_carrier S p 1 j hp).mp hj)
    simp only [pow_one] at he'
    have hj0:0<j:=by
      by_contra! hz;have :j=0:=by omega
      simp [this] at he'
    have hj2:j≤2:=by
      by_contra! hh
      nlinarith [Nat.mul_le_mul_left p hh]
    simp
    omega
  have hc:=Finset.card_le_card hsub
  simp at hc
  omega
#print axioms single_power_carrier_absent
#print axioms all_even_backbone_impossible
#print axioms top_two_prime_carriers_absent
end Erdos287
