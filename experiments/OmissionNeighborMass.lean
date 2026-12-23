module
public import OmissionMass
public import OmissionDensity
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset
/-- The same omitted row bounds selected mass from below by the
reciprocal mass of its right neighbors. -/
theorem right_neighbor_mass (S U F : Finset ℕ)
    (hF : F⊆U) (hd : Disjoint F S)
    (hnext : ∀ i∈F, i+1∈U)
    (hgap : ∀ i∈U, i+1∈U → i∈S ∨ i+1∈S) :
    (∑ i ∈ F, (1:ℚ)/((i:ℚ)+1)) ≤ ∑ i ∈ S, (1:ℚ)/i := by
  classical
  have him : F.image (fun i : ℕ => i+1) ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hgap j (hF hj) (hnext j hj)).resolve_left
      (fun hs => Finset.disjoint_left.mp hd hj hs)
  have he : (∑ i ∈ F.image (fun i : ℕ => i+1), (1:ℚ)/i) =
      ∑ i ∈ F, (1:ℚ)/((i:ℚ)+1) := by
    rw [sum_image (g := fun i : ℕ => i+1) (fun a _ b _ e => by change a+1=b+1 at e; omega)]
    push_cast
    rfl
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg him (fun i _ _ => by positivity)

theorem paired_upper_lower_mass (S U F : Finset ℕ)
    (hF : F⊆U) (hS : S⊆U) (hd : Disjoint F S)
    (hnext : ∀ i∈F, i+1∈U)
    (hgap : ∀ i∈U, i+1∈U → i∈S ∨ i+1∈S)
    (hsum : (∑ i ∈ S, (1:ℚ)/i)=1) :
    (∑ i ∈ F, (1:ℚ)/((i:ℚ)+1)) ≤ 1 ∧
    1+(∑ i ∈ F, (1:ℚ)/i) ≤ ∑ i ∈ U, (1:ℚ)/i := by
  constructor
  · exact (right_neighbor_mass S U F hF hd hnext hgap).trans_eq hsum
  · exact forced_omission_mass S U F hS hF hd.symm hsum

/-- Both neighboring images are forced retained. Taking their union
removes double-counting when two omissions are distance two apart. -/
theorem both_neighbor_mass (S U F : Finset ℕ)
    (hF : F⊆U) (hd : Disjoint F S)
    (hnext : ∀ i∈F, i+1∈U)
    (hprev : ∀ i∈F, 0<i ∧ i-1∈U)
    (hgap : ∀ i∈U, i+1∈U → i∈S ∨ i+1∈S) :
    (∑ i ∈ (F.image (fun i : ℕ => i+1) ∪ F.image (fun i : ℕ => i-1)), (1:ℚ)/i) ≤
      ∑ i ∈ S, (1:ℚ)/i := by
  classical
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rcases mem_union.mp hi with hp|hp
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact (hgap j (hF hj) (hnext j hj)).resolve_left
        (fun hs => Finset.disjoint_left.mp hd hj hs)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      have h : j-1+1=j := by have ht := (hprev j hj).1; omega
      have hJ : j-1+1∈U := by rw [h]; exact hF hj
      have hg := hgap (j-1) (hprev j hj).2 hJ
      exact hg.resolve_right (fun hs => Finset.disjoint_left.mp hd hj (h ▸ hs))
  · intro i _ _
    positivity

#print axioms both_neighbor_mass
#print axioms right_neighbor_mass
#print axioms paired_upper_lower_mass
end Erdos287
