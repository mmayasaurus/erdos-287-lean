import XingTaggedNeighborProtection
namespace Erdos287

/-- A power of a small prime strictly exceeding the cofactor threshold
costs only a constant factor of that threshold. -/
def xingTagPower (p K:ℕ):ℕ:=p^(Nat.log p K+1)

theorem xing_tag_power_bounds (p K:ℕ) (hp:p.Prime) (hK:0<K):
    K<xingTagPower p K ∧ xingTagPower p K≤p*K := by
  unfold xingTagPower
  refine ⟨Nat.lt_pow_succ_log_self hp.one_lt _,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hK.ne')

theorem xing_tag_power_coprime (p K a:ℕ) (hp:p.Prime) (ha:¬p∣a):
    a.Coprime (xingTagPower p K) := by
  exact (hp.coprime_iff_not_dvd.mpr ha).symm.pow_right _

theorem xing_tag_pair_bounds (p q K:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hpq:p≠q) (hpo:Odd p) (hqo:Odd q) (hK:0<K):
    ∃ L R:ℕ,K<L∧K<R∧Odd L∧Odd R∧L.Coprime R∧L*R≤p*q*K^2 ∧
      (∀ a:ℕ,¬p∣a→¬q∣a→a.Coprime L∧a.Coprime R) ∧
      (∀ a:ℕ,a.Prime→a≠p→a≠q→a.Coprime L∧a.Coprime R) := by
  let L:=xingTagPower p K
  let R:=xingTagPower q K
  obtain ⟨hl,hlu⟩:=xing_tag_power_bounds p K hp hK
  obtain ⟨hr,hru⟩:=xing_tag_power_bounds q K hq hK
  have hcop:p.Coprime q:= (Nat.coprime_primes hp hq).mpr hpq
  refine ⟨L,R,hl,hr,hpo.pow,hqo.pow,(hcop.pow_left _).pow_right _,?_,?_,?_⟩
  · calc
      L*R≤(p*K)*(q*K):=Nat.mul_le_mul hlu hru
      _=p*q*K^2:=by ring
  · intro a hpa hqa
    exact ⟨xing_tag_power_coprime p K a hp hpa,xing_tag_power_coprime q K a hq hqa⟩
  · intro a ha hap haq
    exact ⟨((Nat.coprime_primes ha hp).mpr hap).pow_right _,((Nat.coprime_primes ha hq).mpr haq).pow_right _⟩

#print axioms xing_tag_power_bounds
#print axioms xing_tag_power_coprime
#print axioms xing_tag_pair_bounds
end Erdos287
