import CompactUnitEquationTransfer
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The rank-three unit equation suffices to remove the initial-scale
separation penalty; its hypothesis is explicitly retained. -/
theorem unit_equation_growing_targets (h:rankThreeUnitBound) :
    ∃ A F:ℕ,∀ H:ℕ,∀ I:Finset ℕ,3≤H→(∀ p∈I,p.Prime∧p≤H)→
    ∀ N:ℕ,∀ z:ℚ,49/50≤z∧z≤6/5→
      let K:=∑ p∈I,max 1 (deepBase p).card
      let Q:=10000*(N+1)
      let m:=(2*A^2+1)*(H+1)^10*(2^32+1)
      let G:=2*H
      let X:=1000+H+F*(H+1)^15+A*(H+1)^5*Q+Q+N+
        16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)
      ∃ B>N,B≤40*H^(H+1)*G^(Nat.log 2 (A*(H+1)^4)+3)*(X+1)*G^m+20 ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈I,(p:ℤ)^Nat.log p B∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧ |bandMass S-z|≤1/((N:ℚ)+1) :=
  uniform_growing_prime_targets_global (2^32) (rank_three_to_global h)
#print axioms unit_equation_growing_targets
end Erdos287.FreeLayerLift
