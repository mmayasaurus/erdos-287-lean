import ActualInverseDigitPool
open scoped BigOperators
namespace Erdos287

/-- An ordinary prime row with 1008 candidate cofactors can be
compressed to at most 56 actual cleared weights supporting every
digit, even after blocking 100 arbitrary cofactors. -/
theorem compact_1009_actual (F:Finset ℕ) (hF:F.card≤100) :
    ∃ R⊆(Finset.Icc 1 1008)\F,R.card≤56 ∧
      ∀ r<1009,∃ S⊆R,(∑ j∈S,Nat.lcmUpto (1009*1008)/(1009*j))%1009=r ∧ S.card≤56 := by
  letI : Fact (Nat.Prime 1009):=⟨by decide +kernel⟩
  have hC:∀ j∈Finset.Icc 1 1008,0<j ∧ j<1009 ∧ 1009*j≤1009*1008 := by
    intro j hj
    obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hj
    exact ⟨by omega,by omega,Nat.mul_le_mul_left _ h2⟩
  have hsize:2*28+F.card<(Finset.Icc 1 1008).card := by
    rw [Nat.card_Icc]
    omega
  have hcap:1009≤1+2*((Finset.Icc 1 1008).card-F.card-2*28) := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨R,hR,hcard,h⟩:=actual_inverse_compact_pool (1009*1008) 1009
    (by decide) (by decide) (Finset.Icc 1 1008) F 2 28 (Nat.lcmUpto (1009*1008))
    hC (by decide) hsize hcap (by decide +kernel) (fun j hj=>Nat.div_le_self _ _)
  refine ⟨R,hR,hcard,?_⟩
  intro r hr
  obtain ⟨S,hS,hs,_⟩:=h r hr
  exact ⟨S,hS,hs,(Finset.card_le_card hS).trans hcard⟩
#print axioms compact_1009_actual
end Erdos287
