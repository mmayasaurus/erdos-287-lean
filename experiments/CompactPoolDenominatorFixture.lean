import CompactMassCostActual
open scoped BigOperators
namespace Erdos287

/-- A dense cofactor interval, rather than all cofactors, suffices.
For p=1009, 700 available cofactors with 20 blocked sites admit a
82-site actual pool if the exact growth inequalities hold; no
enumeration of its 2^82 masks is performed. -/
theorem compact_middle_fixture (F:Finset ℕ) (hF:F.card≤20) :
    ∃ R⊆((Finset.Icc 309 1008)\F).image (fun j=>1009*j),R.card≤82 ∧
      ∀ r<1009,∃ S⊆R,(∑ j∈S,Nat.lcmUpto (1009*1008)/j)%1009=r ∧
        (∑ j∈S,(1:ℚ)/j)≤(82:ℚ)/311781 := by
  letI : Fact (Nat.Prime 1009):=⟨by decide +kernel⟩
  have hC:∀ j∈Finset.Icc 309 1008,0<j ∧ j<1009 ∧ 1009*j≤1009*1008 ∧ 1009*309≤1009*j := by
    intro j hj
    obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hj
    exact ⟨by omega,by omega,Nat.mul_le_mul_left _ h2,Nat.mul_le_mul_left _ h1⟩
  have hsize:2*41+F.card<(Finset.Icc 309 1008).card := by rw [Nat.card_Icc]; omega
  have hcap:1009≤1+3*((Finset.Icc 309 1008).card-F.card-2*41) := by rw [Nat.card_Icc]; omega
  simpa using compact_actual_mass_cost (1009*1008) 1009 (1009*309)
    (by decide) (by decide) (Finset.Icc 309 1008) F 3 41 (by decide) hC
    (by decide) hsize hcap (by decide +kernel)
#print axioms compact_middle_fixture
end Erdos287
