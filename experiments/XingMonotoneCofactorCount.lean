import XingMonotoneMultiBandLoss
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Multiple cofactors for each prime supply distinct frozen sites,
provided every prime exceeds the cofactor range. The full product
count, not only the number of prime rows, is lost. -/
theorem xing_monotone_cofactor_count (A T U P Q C:Finset ℕ) (M K H:ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P) (hP:P⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hQ:∀ p∈Q,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ))
    (hC:∀ j∈C,0<j∧j≤H) (hlarge:∀ p∈Q,H<p)
    (hProd:∀ p∈Q,∀ j∈C,j*p∈P)
    (hg:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+((Q.card*C.card:ℕ):ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  let F:=(Q×ˢC).image (fun v=>v.2*v.1)
  have hi:Set.InjOn (fun v:ℕ×ℕ=>v.2*v.1) (↑(Q×ˢC):Set (ℕ×ℕ)):=by
    intro u hu v hv he
    change u.2*u.1=v.2*v.1 at he
    obtain ⟨huQ,huC⟩:=Finset.mem_product.mp hu
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    have hp:(u.1).Prime:=(hQ _ huQ).1
    have hdiv:u.1∣v.2*v.1:=by rw [←he];exact dvd_mul_left _ _
    have hnot:¬u.1∣v.2:=fun h=> (not_le_of_gt ((hC _ hvC).2.trans_lt (hlarge _ huQ))) (Nat.le_of_dvd (hC _ hvC).1 h)
    have hpv:u.1∣v.1:=(hp.dvd_mul.mp hdiv).resolve_left hnot
    have hpr:u.1=v.1:=((hQ _ hvQ).1.eq_one_or_self_of_dvd _ hpv).resolve_left hp.ne_one
    have hqr:u.2=v.2:=by
      rw [hpr] at he
      exact Nat.eq_of_mul_eq_mul_right (hQ _ hvQ).1.pos he
    exact Prod.ext hpr hqr
  have hc:F.card=Q.card*C.card:=by rw [Finset.card_image_of_injOn hi,Finset.card_product]
  have hF:F⊆P:=by
    intro n hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hp,hj⟩:=Finset.mem_product.mp hv
    exact hProd _ hp _ hj
  have hf:∀ n∈F,∃ i∈Q,i^1∣n:=by
    intro n hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    exact ⟨v.1,(Finset.mem_product.mp hv).1,by simp⟩
  have h:=xing_monotone_multiband_loss A T U P Q F M K id (fun _=>1) (fun _=>H)
    hA hT hd hpool hF hP hU (fun p hp=>by simpa using hQ p hp) hf hg
  rw [hc] at h
  exact h
#print axioms xing_monotone_cofactor_count
end
end Erdos287
