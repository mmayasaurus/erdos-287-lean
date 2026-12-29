import CompactPrimePole
import PrimeGridContactLogic
namespace Erdos287.CompactPole
theorem prime_grid_contact (S:Finset ℕ) (a M p q m n K x:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hpK:¬p∣K) (hqK:¬q∣K)
    (hm:M/p≤m) (hn:M/q≤n) (hbp:poleBudget m<p) (hbq:poleBudget n<q)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hax:a≤x) (hxM:x<M) (hpx:p∣x) (hqx:q∣x+1) :
    ¬(gridMass S).den∣K := by
  intro hgrid
  have hpNo:=actual_prime_pole_target S M p m K hp hpK hm hbp hS hgrid
  have hqNo:=actual_prime_pole_target S M q n K hq hqK hn hbq hS hgrid
  rcases hg.2.2 x hax hxM with hx|hx
  · exact hpNo x hx hpx
  · exact hqNo (x+1) hx hqx
#print axioms prime_grid_contact
end Erdos287.CompactPole
