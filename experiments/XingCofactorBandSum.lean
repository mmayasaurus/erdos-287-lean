import XingVariableCofactorLoss
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Distinct bands with varying cofactor counts charge their losses
additively, not via a maximum over bands. -/
theorem xing_cofactor_band_sum (A T U P I:Finset ℕ) (Q C:ℕ→Finset ℕ)
    (M K H:ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P) (hP:P⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hQ:∀ i∈I,∀ p∈Q i,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧H<p)
    (hC:∀ i∈I,∀ j∈C i,0<j∧j≤H)
    (hProd:∀ i∈I,∀ p∈Q i,∀ j∈C i,j*p∈P)
    (hdis:(↑I:Set ℕ).PairwiseDisjoint Q)
    (hg:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+((∑ i∈I,(Q i).card*(C i).card:ℕ):ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  let R:=I.biUnion Q
  let D:=fun p:ℕ=> if h:p∈R then C (Classical.choose (Finset.mem_biUnion.mp h)) else ∅
  have he:∀ i∈I,∀ p∈Q i,D p=C i:=by
    intro i hi p hp
    have hr:p∈R:=Finset.mem_biUnion.mpr ⟨i,hi,hp⟩
    dsimp [D]
    rw [dif_pos hr]
    obtain ⟨hj,hpj⟩:=Classical.choose_spec (Finset.mem_biUnion.mp hr)
    have heq:Classical.choose (Finset.mem_biUnion.mp hr)=i:=by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hj hi hne) hpj hp
    rw [heq]
  have hq:∀ p∈R,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ):=by
    intro p hp
    obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨h1,h2,h3,h4,h5,_⟩:=hQ i hi p hp
    exact ⟨h1,h2,h3,h4,h5⟩
  have hc:∀ p∈R,∀ j∈D p,0<j∧j≤H:=by
    intro p hp j hj
    obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp
    rw [he i hi p hp] at hj
    exact hC i hi j hj
  have hl:∀ p∈R,H<p:=by
    intro p hp
    obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp
    exact (hQ i hi p hp).2.2.2.2.2
  have hp:∀ p∈R,∀ j∈D p,j*p∈P:=by
    intro p hp j hj
    obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp
    rw [he i hi p hp] at hj
    exact hProd i hi p hp j hj
  have hh:=xing_variable_cofactor_loss A T U P R D M K H hA hT hd hpool hP hU hq hc hl hp hg
  have hcount:∑ p∈R,(D p).card=∑ i∈I,(Q i).card*(C i).card:=by
    rw [Finset.sum_biUnion hdis]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ∑ p∈Q i,(C i).card:=Finset.sum_congr rfl (fun p hp=>congrArg Finset.card (he i hi p hp))
      _ = _ := by simp
  rwa [hcount] at hh
#print axioms xing_cofactor_band_sum
end
end Erdos287
