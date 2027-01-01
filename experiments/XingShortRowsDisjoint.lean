import XingForbiddenCascade
open scoped BigOperators
namespace Erdos287

/-- Polylogarithmic cofactor caps force short maximal rows to be
disjoint. Iterating only these row deletions cannot create interactions
between distinct primes; additional geometry or longer rows is needed. -/
theorem xing_short_rows_disjoint (M J p q e f:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hM:0<M) (hscale:(J+1)^2≤M)
    (hpH:M/p^e≤J) (hqH:M/q^f≤J)
    (n:ℕ) (hn:0<n) (hnM:n≤M) :
    ¬(p^e∣n∧q^f∣n) := by
  intro ⟨hpn,hqn⟩
  have hpo:0<p^e:=pow_pos hp.pos _
  have hqo:0<q^f:=pow_pos hq.pos _
  have hpl:M < p^e*(J+1):=by
    have hh:M/p^e<J+1:=by omega
    exact (Nat.div_lt_iff_lt_mul hpo).mp hh |>.trans_le (by rw [Nat.mul_comm])
  have hql:M < q^f*(J+1):=by
    have hh:M/q^f<J+1:=by omega
    exact (Nat.div_lt_iff_lt_mul hqo).mp hh |>.trans_le (by rw [Nat.mul_comm])
  have hcop:(p^e).Coprime (q^f):=((hp.coprime_iff_not_dvd.mpr
    (fun h=>hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_left e).pow_right f
  have hd:p^e*q^f∣n:=hcop.mul_dvd_of_dvd_of_dvd hpn hqn
  have hprod:p^e*q^f≤M:=(Nat.le_of_dvd hn hd).trans hnM
  have h1:M*M<(p^e*(J+1))*(q^f*(J+1)):=Nat.mul_lt_mul_of_pos_left hql hM |>.trans_le (Nat.mul_le_mul_right _ hpl.le)
  have h2:p^e*q^f*((J+1)^2)≤M*M:=Nat.mul_le_mul hprod hscale
  nlinarith only [h1,h2,show (p^e*(J+1))*(q^f*(J+1))=p^e*q^f*((J+1)^2) by ring]

#print axioms xing_short_rows_disjoint
end Erdos287
