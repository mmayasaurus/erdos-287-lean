import TwoCarrierReflection
open scoped BigOperators
namespace Erdos287
/-- Two-carrier compensation is impossible when its next power
lies beyond twice the maximum denominator. This also applies
to proper prime powers, not just ordinary high-prime rows. -/
theorem two_carrier_scale_obstruction (S:Finset ℕ) (pos:ℕ→Bool)
    (p e c d K M:ℕ) (hp:p.Prime) (he:0<e)
    (hc:0<c∧c<p) (hd:0<d∧d<p) (hcd:c≠d)
    (h1:p^e*c∈S) (h2:p^e*d∈S)
    (hS:∀ n∈S,0<n∧n≤M)
    (hother:∀ n∈S,n≠p^e*c→n≠p^e*d→¬p^e∣n)
    (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K)
    (hscale:2*M<p^(e+1)):False:=by
  have h:=actual_two_carrier_reflection S pos p e c d K hp he hc hd hcd h1 h2
    (fun n hn=>(hS n hn).1) hother hK hg
  have hsum:p^e*c+p^e*d=p^(e+1):=by rw [←Nat.mul_add,h.2,pow_succ]
  linarith [(hS _ h1).2,(hS _ h2).2]
#print axioms two_carrier_scale_obstruction
end Erdos287
