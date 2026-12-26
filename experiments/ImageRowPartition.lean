import PeeledRowPartition
import OrdinaryPrimeRowTransfer
open scoped BigOperators
namespace Erdos287

/-- Injective relocation preserves a disjoint finite partition. -/
theorem image_row_partition (f:ℕ→ℕ) (hf:Function.Injective f)
    (P:Finset (Finset ℕ)) (C:Finset ℕ)
    (hP:P.biUnion id=C) (hd:(↑P:Set (Finset ℕ)).PairwiseDisjoint id) :
    ((P.image (fun H=>H.image f)).biUnion id)=C.image f ∧
    (↑(P.image (fun H=>H.image f)):Set (Finset ℕ)).PairwiseDisjoint id := by
  classical
  constructor
  · ext n
    constructor
    · intro hn
      obtain ⟨H,hH,hn⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨j,by rw [←hP]; exact Finset.mem_biUnion.mpr ⟨J,hJ,hj⟩,rfl⟩
    · intro hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      rw [←hP] at hj
      obtain ⟨J,hJ,hj⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_biUnion.mpr ⟨J.image f,Finset.mem_image.mpr ⟨J,hJ,rfl⟩,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
  · intro H hH J hJ hne
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hJ
    have huv:U≠V := fun h=>hne (congrArg (fun T:Finset ℕ=>T.image f) h)
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hn
    obtain ⟨v,hv,he'⟩ := Finset.mem_image.mp hm
    have h := hf (he.trans he'.symm)
    subst v
    exact Finset.disjoint_left.mp (hd hU hV huv) hu hv

/-- A subset of a pure cofactor block has the same cleared row sum
as the corresponding inverse sum times a common unit. -/
theorem ordinary_cofactor_image_sum (M p:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p) (H:Finset ℕ)
    (hH:∀ j∈H,0<j ∧ j≤M/p) :
    (∑ n∈H.image (fun j=>p*j),((Nat.lcmUpto M/n:ℕ):ZMod p))=
      ((Nat.lcmUpto M/p:ℕ):ZMod p)*(∑ j∈H,(j:ZMod p)⁻¹) := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hf : Function.Injective (fun j:ℕ=>p*j) := fun i j h=>Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [Finset.sum_image hf.injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj0,hjM⟩ := hH j hj
  have hn:p*j≤M := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hjM
  have hjp:j<p := by
    by_contra! h
    have ht := Nat.mul_le_mul_left p h
    omega
  exact high_weight_inverse (Nat.lcmUpto M) p j
    (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.pos,hpM⟩)) hj0 hjp
    (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hj0,hn⟩))
#print axioms image_row_partition
#print axioms ordinary_cofactor_image_sum
end Erdos287
