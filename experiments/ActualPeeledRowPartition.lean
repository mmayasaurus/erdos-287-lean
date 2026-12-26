import ImageRowPartition
open scoped BigOperators
namespace Erdos287

theorem cofactor_image_inter (A H:Finset ℕ) (p:ℕ) (hp:0<p) :
    A∩H.image (fun j=>p*j)=(H∩ordinaryRowCofactors A p).image (fun j=>p*j) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨ha,hh⟩ := Finset.mem_inter.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hh
    exact Finset.mem_image.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,(ordinary_row_image_mem A p j hp).mpr ha⟩,rfl⟩
  · intro hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hh,ha⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_inter.mpr ⟨(ordinary_row_image_mem A p j hp).mp ha,Finset.mem_image.mpr ⟨j,hh,rfl⟩⟩

/-- The ordinary row has a disjoint partition into actual
denominator sites, every block is neutral in the original cleared
weights, and mixed blocks are confined to the peeled core. -/
theorem actual_peeled_row_partition (A B:Finset ℕ) (M p:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p)
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M)
    (J K:Finset ℕ)
    (hJ:J⊆ordinaryRowCofactors (B\A) p) (hK:K⊆ordinaryRowCofactors (A\B) p)
    (hJzero:∑ j∈ordinaryRowCofactors (B\A) p\J,(j:ZMod p)⁻¹=0)
    (hKzero:∑ j∈ordinaryRowCofactors (A\B) p\K,(j:ZMod p)⁻¹=0)
    (hr:(∑ j∈J,(j:ZMod p)⁻¹)=∑ j∈K,(j:ZMod p)⁻¹) :
    ∃ F:Finset (Finset ℕ),
      F.biUnion id=(((A\B)∪(B\A)).filter (fun n=>p∣n)) ∧
      (↑F:Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ H∈F,signedDelta A B (fun n=>((Nat.lcmUpto M/n:ℕ):ZMod p)) H=0 ∧
        (H⊆(J∪K).image (fun j=>p*j) ∨
          ∃ C:Finset ℕ,H=C.image (fun j=>p*j) ∧
            (C⊆ordinaryRowCofactors (B\A) p ∨ C⊆ordinaryRowCofactors (A\B) p) ∧
            primitiveZero (fun j:ℕ=>(j:ZMod p)⁻¹) C) := by
  classical
  let P:=ordinaryRowCofactors (B\A) p
  let N:=ordinaryRowCofactors (A\B) p
  have hp:Nat.Prime p:=Fact.out
  have hd:Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro j hj hn
    have h1 := (ordinary_row_image_mem (B\A) p j hp.pos).mp hj
    have h2 := (ordinary_row_image_mem (A\B) p j hp.pos).mp hn
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  obtain ⟨F,hF,hFd,hclass⟩ := peeled_row_partition P N J K
    (fun j=>(j:ZMod p)⁻¹) hd hJ hK hJzero hKzero hr
  have hf : Function.Injective (fun j:ℕ=>p*j) := fun i j h=>Nat.eq_of_mul_eq_mul_left hp.pos h
  obtain ⟨he,heD⟩ := image_row_partition (fun j=>p*j) hf F (P∪N) hF hFd
  refine ⟨F.image (fun H=>H.image (fun j=>p*j)),?_,heD,?_⟩
  · rw [he]
    ext n
    constructor
    · intro hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      refine Finset.mem_filter.mpr ⟨?_,dvd_mul_right _ _⟩
      rcases Finset.mem_union.mp hj with hj|hj
      · exact Finset.mem_union_right _ ((ordinary_row_image_mem (B\A) p j hp.pos).mp hj)
      · exact Finset.mem_union_left _ ((ordinary_row_image_mem (A\B) p j hp.pos).mp hj)
    · intro hn
      obtain ⟨hn,⟨j,rfl⟩⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
      rcases Finset.mem_union.mp hn with hn|hn
      · exact Finset.mem_union_right _ ((ordinary_row_image_mem (A\B) p j hp.pos).mpr hn)
      · exact Finset.mem_union_left _ ((ordinary_row_image_mem (B\A) p j hp.pos).mpr hn)
  · intro H hH
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hH
    have hcp:=hclass C hC
    have hzero : (∑ j∈C∩P,(j:ZMod p)⁻¹)=∑ j∈C∩N,(j:ZMod p)⁻¹ := by
      rcases hcp with h|h|h
      · exact h.2
      · have hsub:C⊆P:=h.1.trans Finset.sdiff_subset
        have hdis:Disjoint C N:=hd.mono_left hsub
        rw [Finset.inter_eq_left.mpr hsub,Finset.disjoint_iff_inter_eq_empty.mp hdis,Finset.sum_empty]
        exact h.2.2.1
      · have hsub:C⊆N:=h.1.trans Finset.sdiff_subset
        have hdis:Disjoint C P:=hd.symm.mono_left hsub
        rw [Finset.inter_eq_left.mpr hsub,Finset.disjoint_iff_inter_eq_empty.mp hdis,Finset.sum_empty]
        exact h.2.2.1.symm
    have hpb := ordinary_row_cofactor_bounds (B\A) M p hp hh
      (fun n hn=>hB n (Finset.mem_sdiff.mp hn).1)
    have hnb := ordinary_row_cofactor_bounds (A\B) M p hp hh
      (fun n hn=>hA n (Finset.mem_sdiff.mp hn).1)
    refine ⟨?_,?_⟩
    · unfold signedDelta
      rw [cofactor_image_inter (B\A) C p hp.pos,cofactor_image_inter (A\B) C p hp.pos]
      rw [ordinary_cofactor_image_sum M p hpM hh _ (fun j hj=>⟨(hpb j (Finset.mem_inter.mp hj).2).1,(hpb j (Finset.mem_inter.mp hj).2).2.1⟩),
          ordinary_cofactor_image_sum M p hpM hh _ (fun j hj=>⟨(hnb j (Finset.mem_inter.mp hj).2).1,(hnb j (Finset.mem_inter.mp hj).2).2.1⟩)]
      rw [hzero,sub_self]
    · rcases hcp with h|h|h
      · exact Or.inl (Finset.image_subset_image h.1)
      · exact Or.inr ⟨C,rfl,Or.inl (h.1.trans Finset.sdiff_subset),h.2⟩
      · exact Or.inr ⟨C,rfl,Or.inr (h.1.trans Finset.sdiff_subset),h.2⟩
#print axioms cofactor_image_inter
#print axioms actual_peeled_row_partition
end Erdos287
