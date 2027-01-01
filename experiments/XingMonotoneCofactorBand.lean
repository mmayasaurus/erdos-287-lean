import XingMonotoneMultiBandLoss
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Any fixed positive cofactor j provides an entire extra band of
frozen sites at sufficiently large scale. This theorem takes the
geometry and row-height conditions explicitly, rather than
requiring a new sieve proof for each chosen j. -/
theorem xing_monotone_cofactor_band (A T U P Q:Finset ℕ) (M K j H:ℕ)
    (hj:0<j) (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P) (hP:P⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hQ:∀ p∈Q,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧j*p∈P)
    (hg:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+(Q.card:ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  let F:=Q.image fun p=>j*p
  have hc:F.card=Q.card:=Finset.card_image_of_injective Q (fun x y h=>Nat.eq_of_mul_eq_mul_left hj h)
  have hF:F⊆P:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    exact (hQ p hp).2.2.2.2.2
  have hf:∀ n∈F,∃ i∈Q,i^1∣n:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    exact ⟨p,hp,by simpa [pow_one] using (dvd_mul_left p j)⟩
  have h:=xing_monotone_multiband_loss A T U P Q F M K id (fun _=>1) (fun _=>H)
    hA hT hd hpool hF hP hU (fun p hp=>by simpa using (show p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ) from
    ⟨(hQ p hp).1,(hQ p hp).2.1,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1,(hQ p hp).2.2.2.2.1⟩)) hf hg
  simpa [hc] using h
#print axioms xing_monotone_cofactor_band
end
end Erdos287
