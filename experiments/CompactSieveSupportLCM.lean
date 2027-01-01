import Mathlib.Tactic
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A shared prime support cannot be charged twice when the
complete modulus is squarefree. This arithmetic observation
does not itself establish any factorable signed weight. -/
theorem squarefree_lcm_product_bound (d e g:ℕ)
    (hd:0<d) (he:0<e) (hg:0<g)
    (hgd:g∣d) (hge:g∣e) :
    Nat.lcm d e*g≤d*e := by
  have h : g≤Nat.gcd d e:=Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd) (Nat.dvd_gcd hgd hge)
  calc
    _≤Nat.lcm d e*Nat.gcd d e:=Nat.mul_le_mul_left _ h
    _=d*e:=by rw [Nat.mul_comm,Nat.gcd_mul_lcm]

/-- The exact overlap credit: using an lcm instead of a product
saves precisely the gcd of the two support moduli. -/
theorem support_lcm_exact_credit (d e:ℕ) :
    Nat.lcm d e*Nat.gcd d e=d*e := by rw [Nat.mul_comm,Nat.gcd_mul_lcm]

/-- If only coprime disjoint factors occur, lcm accounting cannot
save anything. This identifies an obstruction to reducing the
worst-case factorization exponent solely by overlapping support. -/
theorem coprime_support_no_credit (d e:ℕ) (hc:Nat.Coprime d e) :
    Nat.lcm d e=d*e := by
  have h:=support_lcm_exact_credit d e
  rw [hc.gcd_eq_one,mul_one] at h
  exact h

/-- A genuinely shared factor with a provable lower bound can
reduce the worst-case lcm level. All hypotheses are pointwise. -/
theorem shared_support_budget (d e D E G:ℕ)
    (hG:0<G) (hd:d≤D) (he:e≤E) (hg:G≤Nat.gcd d e) :
    Nat.lcm d e≤D*E/G := by
  apply (Nat.le_div_iff_mul_le hG).2
  calc
    _≤Nat.lcm d e*Nat.gcd d e:=Nat.mul_le_mul_left _ hg
    _=d*e:=support_lcm_exact_credit d e
    _≤D*E:=Nat.mul_le_mul hd he

#print axioms squarefree_lcm_product_bound
#print axioms support_lcm_exact_credit
#print axioms coprime_support_no_credit
#print axioms shared_support_budget
end Erdos287.CompactPole
