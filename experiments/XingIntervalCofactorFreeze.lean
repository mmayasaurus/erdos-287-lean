import XingFiveCofactorFreeze
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
theorem xing_interval_cofactor_row_unique (A B:Finset ℕ) (q M L H:ℕ)
    (hq:0<q) (hM:M<(H+1)*q)
    (hL:∀ n∈A∪B,L*q≤n)
    (hinj:∀ X Y:Finset ℕ,X⊆Finset.Icc L H→Y⊆Finset.Icc L H→
      (∑ j∈X,(1:ℚ)/j)=∑ j∈Y,(1:ℚ)/j→X=Y) (hA:∀ n∈A,0<n∧n≤M∧q∣n)
    (hB:∀ n∈B,0<n∧n≤M∧q∣n)
    (hm:(∑ n∈A,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n):A=B:=by
  have hsub (S:Finset ℕ) (hS:S⊆A∪B) (hs:∀ n∈S,0<n∧n≤M∧q∣n):S.image (fun n=>n/q)⊆Finset.Icc L H:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨h0,hM',hd⟩:=hs n hn
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.mul_comm] using hL n (hS hn)),
      by have hh: n/q<H+1:=(Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hM'.trans_lt hM);omega⟩
  have hsum (S:Finset ℕ) (hs:∀ n∈S,0<n∧n≤M∧q∣n):
      (∑ j∈S.image (fun n=>n/q),(1:ℚ)/j)=(q:ℚ)*(∑ n∈S,(1:ℚ)/n):=by
    rw [Finset.sum_image,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro n hn
      have he:((n/q:ℕ):ℚ)*(q:ℚ)=n:=by exact_mod_cast Nat.div_mul_cancel (hs n hn).2.2
      have hq':(q:ℚ)≠0:=by positivity
      have hn':(n:ℚ)≠0:=by exact_mod_cast (hs n hn).1.ne'
      have hd':((n/q:ℕ):ℚ)≠0:=by
        intro h;rw [h,zero_mul] at he;exact hn' he.symm
      field_simp
      linarith
    · intro a ha b hb he
      have ha':=Nat.div_mul_cancel (hs a ha).2.2
      have hb':=Nat.div_mul_cancel (hs b hb).2.2
      change a/q=b/q at he
      rw [he] at ha'
      exact ha'.symm.trans hb'
  have h:=hinj _ _ (hsub A Finset.subset_union_left hA) (hsub B Finset.subset_union_right hB) (by rw [hsum A hA,hsum B hB,hm])
  have he (S:Finset ℕ) (hs:∀ n∈S,0<n∧n≤M∧q∣n): (S.image (fun n=>n/q)).image (fun j=>j*q)=S:=by
    rw [Finset.image_image]
    exact Finset.image_congr (fun n hn=>Nat.div_mul_cancel (hs n hn).2.2) |>.trans Finset.image_id
  exact (he A hA).symm.trans ((congrArg (fun S:Finset ℕ=>S.image (fun j=>j*q)) h).trans (he B hB))

theorem xing_interval_cofactor_freeze (A B U:Finset ℕ) (M K p e L H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M) (hK:¬p^e∣K)
    (hM:M<(H+1)*p^e) (hlog:7*(H:ℝ)<Real.log (p:ℝ)) (hH:0<H)
    (hL:∀ n∈U,L*p^e≤n)
    (hinj:∀ X Y:Finset ℕ,X⊆Finset.Icc L H→Y⊆Finset.Icc L H→
      (∑ j∈X,(1:ℚ)/j)=∑ j∈Y,(1:ℚ)/j→X=Y)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) :=by
  let R:=U.filter (fun n=>p^e∣n)
  have hheight:M/p^e≤H:=by
    have hh:M/p^e<H+1:=(Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by simpa [Nat.mul_comm] using hM)
    omega
  have hmass:=xing_equal_mass_log_row A B U M K p e H hp he hA hB hU hK hheight hH hlog hgrid
  have cond (S:Finset ℕ) (hs:S⊆U):∀ n∈S∩R,0<n∧n≤M∧p^e∣n:=by
    intro n hn
    have hh:=hU n (hs (Finset.mem_inter.mp hn).1)
    exact ⟨hh.1,hh.2,(Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2⟩
  have heta:A∩R=B∩R:=xing_interval_cofactor_row_unique _ _ _ M L H (pow_pos hp.pos _) hM
      (fun n hn=>hL n (by rcases Finset.mem_union.mp hn with h|h; exact hA (Finset.mem_inter.mp h).1; exact hB (Finset.mem_inter.mp h).1)) hinj (cond A hA) (cond B hB) hmass
  intro n hn hdiv
  have hh:=congrArg (fun S:Finset ℕ=>n∈S) heta
  simpa [R,hn,hdiv] using hh

#print axioms xing_interval_cofactor_row_unique
#print axioms xing_interval_cofactor_freeze
end
end Erdos287
