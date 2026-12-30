import CompactPolynomialMassBudget
import CompactRatDenClear
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A growing initial segment of all primes is absent from the reduced
denominator of an almost-one gap-safe sum, with explicit size control. -/
theorem quantitative_prime_clear_explicit :
    ∃ A C:ℕ,∀ H≥10,
      let m:=1+(H+1)^2
      let G:=2*H*(max 1 (A*(H+1)^4)+1)
      ∃ B>H,B≤40*H^(H+1)*G^(m+2*Nat.log 2 (A*(H+1)^4)+5)*(C*(H+1)^15)*G^m+20 ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,p.Prime→p≤H→¬p∣(bandMass S).den) ∧
      |bandMass S-1|≤1/((H:ℚ)+1) := by
  obtain ⟨A,F,hAF⟩:=uniform_growing_prime_targets_all_cofactor
  refine ⟨A,F+10000*A+100000000000+1,?_⟩
  intro H hH m G
  let I:=(Finset.range (H+1)).filter Nat.Prime
  have hI:∀ p∈I,p.Prime∧p≤H:=by
    intro p hp
    obtain ⟨hl,hp'⟩:=Finset.mem_filter.mp hp
    exact ⟨hp',by have :=Finset.mem_range.mp hl;omega⟩
  obtain ⟨B,hB,hu,S,hS,hgap,hmod,hmass⟩:=hAF H I (by omega) hI H 1 (by norm_num)
  have hK:=full_prime_pool_card_bound I H hI
  have hx:=polynomial_mass_budget A F H (∑ p∈I,max 1 (deepBase p).card) (by omega) hK
  refine ⟨B,hB,hu.trans ?_,S,hS,hgap,?_,hmass⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right (G^m) (Nat.mul_le_mul_left (40*H^(H+1)*G^(m+2*Nat.log 2 (A*(H+1)^4)+5)) hx)) 20
  · intro p hp hpH
    have hpin:p∈I:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
    have hs:S⊆Finset.Icc 2 B:=by
      intro d hd
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (hS hd)
      exact Finset.mem_Icc.mpr ⟨by omega,hu⟩
    exact bandMass_den_clear B p S hs hp (hmod p hpin)
#print axioms quantitative_prime_clear_explicit
end Erdos287.FreeLayerLift
