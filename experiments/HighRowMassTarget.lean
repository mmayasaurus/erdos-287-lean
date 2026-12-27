import HighRowMassTransfer
open scoped BigOperators
namespace Erdos287

/-- The cascade pins down actual selected-row masses for a hypothesized
sum-one list with every even carrier selected, given its exact joint
row target. It does not assert this target for arbitrary solutions. -/
theorem actual_high_row_mass_cascade (S:Finset ℕ)
    (hS:S⊆Finset.Icc 224 900) (hEven:∀ n∈Finset.Icc 224 900,n%2=0→n∈S)
    (hs:gridMass S=1)
    (ht:∑ p∈highCascadeRows,gridMass (S.filter (fun n=>p∣n))=highCascadeTarget) :
    gridMass (S.filter (fun n=>41∣n))=6768533/232792560 ∧
    gridMass (S.filter (fun n=>47∣n))=6081359/232792560 ∧
    gridMass (S.filter (fun n=>59∣n))=4498098/232792560 :=
  highCascade_unique_masses _ (fun p hp=>highCascade_prime_row S p hp hS hEven hs) ht

def highCascadeOptional : Finset ℕ :=
  highCascadeRows.biUnion (fun p=>(highCascadeOdd p).image (fun j=>p*j))
def highCascadeBaseline : Finset ℕ := (Finset.Icc 224 900).filter (fun n=>n%2=0)

theorem highCascade_optional_card : highCascadeOptional.card=22 := by decide +kernel
theorem highCascade_gap_choices (A:Finset ℕ) (ha:A⊆highCascadeOptional) :
    gapSafe (highCascadeBaseline∪A) 224 900 := by
  refine ⟨by exact Finset.mem_union_left _ (by decide),by exact Finset.mem_union_left _ (by decide),?_⟩
  intro i hi hm
  by_cases he:i%2=0
  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi,by omega⟩,he⟩))
  · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩))
#print axioms actual_high_row_mass_cascade
#print axioms highCascade_gap_choices
#print axioms highCascade_optional_card
end Erdos287
