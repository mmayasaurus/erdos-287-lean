import XingShortRowQuotient
import XingTruncatedSingleton
import XingParityWallReserve
open scoped BigOperators
namespace Erdos287

/-- A large prime next to a forced omitted double prohibits an
odd-grid-compatible gap-safe pattern, before any Fourier correction.
Finding such a pair at every sufficiently large endpoint is not proved. -/
theorem xing_large_prime_double_contact (A:Finset ℕ) (a M Y p q:ℕ)
    (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hq:q.Prime) (hp3:3<p)
    (hpY:Y<p) (hqY:Y<q) (h2:2*p≤M) (h3:M<3*p)
    (hqM:q≤M) (hqb:M<2*q) (hnear:q=2*p+1∨2*p=q+1)
    (hlo:a≤2*p) (hloq:a≤q) (hA:∀ n∈A,0<n∧n≤M)
    (hgap:gapSafe A a M)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):False:=by
  have hn:2*p∉A:=(xing_short_row_quotient A Y M p hY0 hY hp hp3 hpY h2 h3 hA hpass).2
  have hqnot:q∉A:=xing_singleton_quotient A Y M q hY0 hY hq hqY hqM hqb hA hpass
  rcases hnear with h|h
  · have he:=hgap.2.2 (2*p) hlo (by omega)
    rw [←h] at he
    exact he.elim hn hqnot
  · have he:=hgap.2.2 q hloq (by omega)
    rw [←h] at he
    exact he.elim hqnot hn

#print axioms xing_large_prime_double_contact
end Erdos287
