import ChenResidualCrossFiberCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def chenIntegralU:Finset ℕ:={4,6,8,10,12,14}
def chenIntegralV:Finset ℕ:={3,5,7,9,11,13,15}
def chenIntegralW (n:ℕ):ℚ:=1/n
/-- An actual integral target exists with both endpoints present,
but the two rows cannot be glued together with the gap rule. -/
theorem chen_integral_fixture_pairs :
    ∀ A∈chenIntegralU.powerset,
      ∀ B∈reciprocalMassFiber chenIntegralV chenIntegralW
        (1-∑ n∈A,chenIntegralW n),
      3∈A∪B→15∈A∪B→A={4,6,10,12}∧B={3,15} := by
  decide +kernel

theorem chen_integral_fixture_unique (S:Finset ℕ)
    (hS:S⊆Finset.Icc 3 15) (h3:3∈S) (h15:15∈S)
    (hs:∑ n∈S,chenIntegralW n=1):
    S={3,4,6,10,12,15} := by
  have hc:chenIntegralU∪chenIntegralV=Finset.Icc 3 15:=by decide
  have hd:Disjoint chenIntegralU chenIntegralV:=by decide
  have hp:S∩chenIntegralU∪S∩chenIntegralV=S:=by
    ext n
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · tauto
    · intro hn
      have h:=Finset.mem_union.mp (by rw [hc];exact hS hn)
      tauto
  have he:(∑ n∈S∩chenIntegralU,chenIntegralW n)+(∑ n∈S∩chenIntegralV,chenIntegralW n)=1:=by
    rw [←Finset.sum_union (hd.mono Finset.inter_subset_right Finset.inter_subset_right),hp]
    exact hs
  have hA:S∩chenIntegralU∈chenIntegralU.powerset:=Finset.mem_powerset.mpr Finset.inter_subset_right
  have hB:S∩chenIntegralV∈reciprocalMassFiber chenIntegralV chenIntegralW
      (1-∑ n∈S∩chenIntegralU,chenIntegralW n):=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,by linarith⟩
  have h:=chen_integral_fixture_pairs _ hA _ hB (by rwa [hp]) (by rwa [hp])
  rw [←hp,h.1,h.2]
  decide

theorem chen_integral_fixture_no_gap (S:Finset ℕ)
    (hS:S⊆Finset.Icc 3 15) (hgap:gapSafe S 3 15)
    (hs:∑ n∈S,chenIntegralW n=1):False := by
  rw [chen_integral_fixture_unique S hS hgap.1 hgap.2.1 hs] at hgap
  have h:=hgap.2.2 7 (by decide) (by decide)
  exact (by decide : ¬(7∈({3,4,6,10,12,15}:Finset ℕ)∨8∈({3,4,6,10,12,15}:Finset ℕ))) h

#print axioms chen_integral_fixture_pairs
#print axioms chen_integral_fixture_unique
#print axioms chen_integral_fixture_no_gap
end
end Erdos287
