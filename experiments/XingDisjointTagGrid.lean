import XingTaggedGridBarrier
open scoped BigOperators
namespace Erdos287

/-- Complementary coprime tag families remove the inherited common
factor when both families contain all prime-power row witnesses
away from their own tags. -/
theorem xing_complementary_tag_cover (Q G H:ℕ) (S T:Finset ℕ)
    (hQ:0<Q) (hcop:G.Coprime H)
    (hS:∀ n∈S,n∣Q) (hT:∀ n∈T,n∣Q)
    (hcoverS:∀ p:ℕ,p.Prime→¬p∣G→∃ n∈S,p^Q.factorization p∣n)
    (hcoverT:∀ p:ℕ,p.Prime→¬p∣H→∃ n∈T,p^Q.factorization p∣n):
    (S∪T).lcm id=Q := by
  classical
  let D:=(S∪T).lcm id
  have hd:D∣Q:=Finset.lcm_dvd (fun n hn=>(Finset.mem_union.mp hn).elim (hS n) (hT n))
  have hQd:Q∣D:=by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd D Q).mpr
    intro p e hp he
    have he':e≤Q.factorization p:=(hp.pow_dvd_iff_le_factorization hQ.ne').mp he
    have hpow:p^e∣p^Q.factorization p:=pow_dvd_pow _ he'
    by_cases hpg:p∣G
    · have hph:¬p∣H:=by
        intro hh
        have h:p∣1:=by rw [←hcop];exact Nat.dvd_gcd hpg hh
        exact hp.ne_one (Nat.dvd_one.mp h)
      obtain ⟨n,hn,hpn⟩:=hcoverT p hp hph
      exact (hpow.trans hpn).trans (Finset.dvd_lcm (Finset.mem_union_right _ hn))
    · obtain ⟨n,hn,hpn⟩:=hcoverS p hp hpg
      exact (hpow.trans hpn).trans (Finset.dvd_lcm (Finset.mem_union_left _ hn))
  exact Nat.dvd_antisymm hd hQd

#print axioms xing_complementary_tag_cover
end Erdos287
