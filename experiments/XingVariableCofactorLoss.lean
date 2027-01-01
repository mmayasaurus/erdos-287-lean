import XingMonotoneCofactorCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The cofactor menu can now be different at every prime. This
allows simultaneous use of all eligible cofactors in many height
bands, rather than requiring one common rectangular product. -/
theorem xing_variable_cofactor_loss (A T U P Q:Finset ℕ) (C:ℕ→Finset ℕ)
    (M K H:ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P) (hP:P⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hQ:∀ p∈Q,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ))
    (hC:∀ p∈Q,∀ j∈C p,0<j∧j≤H) (hlarge:∀ p∈Q,H<p)
    (hProd:∀ p∈Q,∀ j∈C p,j*p∈P)
    (hg:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+((∑ p∈Q,(C p).card:ℕ):ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  let G:=fun p:ℕ=>(C p).image (fun j=>j*p)
  let F:=Q.biUnion G
  have hG:∀ p∈Q,(G p).card=(C p).card:=by
    intro p hp
    apply Finset.card_image_of_injective
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right (hQ p hp).1.pos he
  have hdis:∀ p∈Q,∀ q∈Q,p≠q→Disjoint (G p) (G q):=by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hm
    have hdiv:p∣j*q:=by rw [he];exact dvd_mul_left _ _
    have hnot:¬p∣j:=fun h=> (not_le_of_gt ((hC q hq j hj).2.trans_lt (hlarge p hp))) (Nat.le_of_dvd (hC q hq j hj).1 h)
    exact hne (((hQ q hq).1.eq_one_or_self_of_dvd _ ((hQ p hp).1.dvd_mul.mp hdiv |>.resolve_left hnot)).resolve_left (hQ p hp).1.ne_one)
  have hc:F.card=∑ p∈Q,(C p).card:=by
    rw [Finset.card_biUnion hdis]
    exact Finset.sum_congr rfl hG
  have hF:F⊆P:=by
    intro n hn
    obtain ⟨p,hp,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    exact hProd p hp j hj
  have hf:∀ n∈F,∃ i∈Q,i^1∣n:=by
    intro n hn
    obtain ⟨p,hp,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    exact ⟨p,hp,by simp⟩
  have h:=xing_monotone_multiband_loss A T U P Q F M K id (fun _=>1) (fun _=>H)
    hA hT hd hpool hF hP hU (fun p hp=>by simpa using hQ p hp) hf hg
  rwa [hc] at h

#print axioms xing_variable_cofactor_loss
end
end Erdos287
