import XingTaggedGridBarrier
open scoped BigOperators
namespace Erdos287

/-- Remove the full prime-power factors supported on two tags.
The residual grid is precisely the quotient by these factors. -/
theorem xing_reduced_two_tag_grid (Y p q:ℕ) (hY:0<Y)
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q) (hpo:Odd p) (hqo:Odd q):
    let Q:=xingOddLCM Y
    let G:=p^Nat.log p Y*q^Nat.log q Y
    G∣Q∧ (Q/G).Coprime (p*q) ∧
      ∀ n:ℕ,n∣Q→n.Coprime (p*q)→n∣Q/G := by
  dsimp
  let Q:=xingOddLCM Y
  let G:=p^Nat.log p Y*q^Nat.log q Y
  have hQ:0<Q:=xing_odd_lcm_pos _
  have hG:0<G:=mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hpv:Q.factorization p=Nat.log p Y:=xing_odd_lcm_exact Y p hp hpo hY
  have hqv:Q.factorization q=Nat.log q Y:=xing_odd_lcm_exact Y q hq hqo hY
  have hpd:p^Nat.log p Y∣Q:=(hp.pow_dvd_iff_le_factorization hQ.ne').mpr (le_of_eq hpv.symm)
  have hqd:q^Nat.log q Y∣Q:=(hq.pow_dvd_iff_le_factorization hQ.ne').mpr (le_of_eq hqv.symm)
  have hcop:p.Coprime q:=(Nat.coprime_primes hp hq).mpr hpq
  have hgd:G∣Q:=((hcop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd hpd hqd
  have hQG:0<Q/G:=Nat.div_pos (Nat.le_of_dvd hQ hgd) hG
  have he:(Q/G)*G=Q:=Nat.div_mul_cancel hgd
  have hGp:G.factorization p=Nat.log p Y:=by
    dsimp [G]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,hp.factorization_pow,hq.factorization_pow]
    simp [hpq,Ne.symm hpq]
  have hGq:G.factorization q=Nat.log q Y:=by
    dsimp [G]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),Finsupp.add_apply,hp.factorization_pow,hq.factorization_pow]
    simp [hpq,Ne.symm hpq]
  have hval (r:ℕ):(Q/G).factorization r+G.factorization r=Q.factorization r:=by
    have hh:=congrArg (fun n:ℕ=>n.factorization r) he
    rwa [Nat.factorization_mul hQG.ne' hG.ne',Finsupp.add_apply] at hh
  have hnotp:¬p∣Q/G:=by
    intro h
    have hh:=hp.factorization_pos_of_dvd hQG.ne' h
    have hv:=hval p
    omega
  have hnotq:¬q∣Q/G:=by
    intro h
    have hh:=hq.factorization_pos_of_dvd hQG.ne' h
    have hv:=hval q
    omega
  refine ⟨hgd,((hp.coprime_iff_not_dvd.mpr hnotp).symm).mul_right ((hq.coprime_iff_not_dvd.mpr hnotq).symm),?_⟩
  intro n hn hc
  have hc1:n.Coprime p:=hc.of_dvd_right (dvd_mul_right p q)
  have hc2:n.Coprime q:=hc.of_dvd_right (dvd_mul_left q p)
  have hnc:n.Coprime G:=(hc1.pow_right _).mul_right (hc2.pow_right _)
  exact hnc.dvd_of_dvd_mul_right (by rw [he];exact hn)

#print axioms xing_reduced_two_tag_grid
end Erdos287
