import CompactResidualPoleCount
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Quantitative strict near-misses whose remaining arithmetic obstruction
is witnessed by a prime in a selected physical denominator. -/
theorem strict_residual_endpoint :
    ∃ A C:ℕ,∀ H≥100,
      let m:=1+(H+1)^2
      let G:=2*H*(max 1 (A*(H+1)^4)+1)
      ∃ B>H,B≤40*H^(H+1)*G^(m+2*Nat.log 2 (A*(H+1)^4)+5)*(C*(H+1)^15)*G^m+20 ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      0<1-bandMass S ∧ 1-bandMass S≤3/((H:ℚ)+1) ∧
      (∀ p:ℕ,p.Prime→p≤H→¬p∣(bandMass S).den) ∧
      ∃ q:ℕ,q.Prime∧H<q∧q≤B∧q∣(bandMass S).den∧H<(bandMass S).den ∧
        ∃ d∈S,q∣d := by
  obtain ⟨A,C,h⟩:=quantitative_strict_prime_clear
  refine ⟨A,C,?_⟩
  intro H hH m G
  obtain ⟨B,hB,hu,S,hS,hg,hclear,hstrict,herr⟩:=h H hH
  obtain ⟨q,hp,hq,hd,hden⟩:=strict_clear_residual (bandMass S) H hH ⟨hstrict,herr⟩ hclear
  have hS':S⊆Finset.Icc 2 B:=by
    intro d hd'
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (hS hd')
    exact Finset.mem_Icc.mpr ⟨by omega,hu⟩
  obtain ⟨d,hd',hqd⟩:=residual_prime_has_carrier B q S hS' hp hd
  have hd2:=Finset.mem_Icc.mp (hS' hd')
  exact ⟨B,hB,hu,S,hS,hg,hstrict,herr,hclear,q,hp,hq,(Nat.le_of_dvd (by omega) hqd).trans hd2.2,hd,hden,d,hd',hqd⟩
#print axioms strict_residual_endpoint
end Erdos287.FreeLayerLift
