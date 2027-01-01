import XingResidualGridCriterion
import ThresholdLCMDivisor
import XingOddLCMExact
namespace Erdos287

/-- The exact grid clears all powers of 2, and the upper part of
every odd prime row above the smoothness threshold. -/
theorem xing_odd_complement_val (Y M p:ℕ) (hY:Y≤M) (hY0:0<Y) (hp:p.Prime):
    (Nat.lcmUpto M/xingOddLCM Y).factorization p=
      if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y := by
  let Q:=xingOddLCM Y
  let C:=Nat.lcmUpto M/Q
  have hQ:0<Q:=xing_odd_lcm_pos _
  have hd:Q∣Nat.lcmUpto M:=xing_odd_lcm_dvd_full Y M hY
  have hC:0<C:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd) hQ
  have he:C*Q=Nat.lcmUpto M:=Nat.div_mul_cancel hd
  have hv:=congrArg (fun n:ℕ=>n.factorization p) he
  rw [Nat.factorization_mul hC.ne' hQ.ne',Finsupp.add_apply,Nat.factorization_lcmUpto _ hp] at hv
  change C.factorization p=_
  by_cases h:p=2
  · subst p
    rw [if_pos rfl]
    have hfac:Q.factorization 2=0:=by
      by_contra! hh
      have hdiv:2∣Q:=Nat.dvd_of_factorization_pos hh
      obtain ⟨a,ha⟩:=xing_odd_lcm_odd Y
      change xingOddLCM Y=2*a+1 at ha
      change 2∣xingOddLCM Y at hdiv
      omega
    omega
  · rw [if_neg h]
    have ho:Odd p:=by
      rcases hp.eq_two_or_odd with h2|ho
      · exact (h h2).elim
      · exact Nat.odd_iff.mpr ho
    have hfac:Q.factorization p=Nat.log p Y:=xing_odd_lcm_exact Y p hp ho hY0
    omega

/-- The residue condition is exactly a family of prime-power divisibilities,
not just a small number of ordinary prime checks. -/
theorem xing_quotient_pass_iff_rows (Y M N:ℕ) (hY:Y≤M) (hY0:0<Y):
    Nat.lcmUpto M/xingOddLCM Y∣N ↔
    ∀ p:ℕ,p.Prime→p^(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y)∣N := by
  let C:=Nat.lcmUpto M/xingOddLCM Y
  have hC:0<C:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (xing_odd_lcm_dvd_full Y M hY)) (xing_odd_lcm_pos _)
  constructor
  · intro hd p hp
    have hpow:p^C.factorization p∣C:=(hp.pow_dvd_iff_le_factorization hC.ne').mpr le_rfl
    rw [xing_odd_complement_val Y M p hY hY0 hp] at hpow
    exact hpow.trans hd
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd N C).mpr
    intro p e hp he
    have hle:e≤C.factorization p:=(hp.pow_dvd_iff_le_factorization hC.ne').mp he
    have hv:=xing_odd_complement_val Y M p hY hY0 hp
    exact (pow_dvd_pow p (hle.trans_eq hv)).trans (h p hp)

#print axioms xing_odd_complement_val
#print axioms xing_quotient_pass_iff_rows
end Erdos287
