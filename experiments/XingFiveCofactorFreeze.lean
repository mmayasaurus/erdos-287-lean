import XingEqualMassLogRow
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Exact reciprocal subset sums of the five smallest positive
cofactors are injective (unlike six cofactors). This checks just
32 scaled integer weights, independent of the large prime. -/
theorem xing_five_cofactor_inj (A B:Finset ℕ)
    (hA:A⊆Finset.Icc 1 5) (hB:B⊆Finset.Icc 1 5)
    (hm:(∑ j∈A,(1:ℚ)/j)=∑ j∈B,(1:ℚ)/j):A=B:=by
  have ht:∀ A∈(Finset.Icc 1 5 :Finset ℕ).powerset,
      ∀ B∈(Finset.Icc 1 5 :Finset ℕ).powerset,
      (∑ j∈A,(1:ℚ)/j)=(∑ j∈B,(1:ℚ)/j)→A=B:=by decide +kernel
  exact ht A (Finset.mem_powerset.mpr hA) B (Finset.mem_powerset.mpr hB) hm

/-- If at most five multiples fit, equality of the row masses forces
equality of the whole local selection, including signed changes. -/
theorem xing_five_cofactor_row_unique (A B:Finset ℕ) (q M:ℕ)
    (hq:0<q) (hM:M<6*q) (hA:∀ n∈A,0<n∧n≤M∧q∣n)
    (hB:∀ n∈B,0<n∧n≤M∧q∣n)
    (hm:(∑ n∈A,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n):A=B:=by
  have hsub (S:Finset ℕ) (hs:∀ n∈S,0<n∧n≤M∧q∣n):S.image (fun n=>n/q)⊆Finset.Icc 1 5:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨h0,hM',hd⟩:=hs n hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) hq,
      by have hh: n/q<6:=(Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hM'.trans_lt hM);omega⟩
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
  have h:=xing_five_cofactor_inj _ _ (hsub A hA) (hsub B hB) (by rw [hsum A hA,hsum B hB,hm])
  have he (S:Finset ℕ) (hs:∀ n∈S,0<n∧n≤M∧q∣n): (S.image (fun n=>n/q)).image (fun j=>j*q)=S:=by
    rw [Finset.image_image]
    exact Finset.image_congr (fun n hn=>Nat.div_mul_cancel (hs n hn).2.2) |>.trans Finset.image_id
  exact (he A hA).symm.trans ((congrArg (fun S:Finset ℕ=>S.image (fun j=>j*q)) h).trans (he B hB))

theorem xing_five_cofactor_freeze (A B U:Finset ℕ) (M K p e:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M) (hK:¬p^e∣K)
    (hM:M<6*p^e) (hlog:35<Real.log (p:ℝ))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) :=by
  let R:=U.filter (fun n=>p^e∣n)
  have hheight:M/p^e≤5:=by
    have hh:M/p^e<6:=(Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by simpa [Nat.mul_comm] using hM)
    omega
  have hmass:=xing_equal_mass_log_row A B U M K p e 5 hp he hA hB hU hK hheight (by decide) (by norm_num;exact hlog) hgrid
  have cond (S:Finset ℕ) (hs:S⊆U):∀ n∈S∩R,0<n∧n≤M∧p^e∣n:=by
    intro n hn
    have hh:=hU n (hs (Finset.mem_inter.mp hn).1)
    exact ⟨hh.1,hh.2,(Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2⟩
  have heta:A∩R=B∩R:=xing_five_cofactor_row_unique _ _ _ M (pow_pos hp.pos _) hM (cond A hA) (cond B hB) hmass
  intro n hn hdiv
  have hh:=congrArg (fun S:Finset ℕ=>n∈S) heta
  simpa [R,hn,hdiv] using hh

#print axioms xing_five_cofactor_inj
#print axioms xing_five_cofactor_row_unique
#print axioms xing_five_cofactor_freeze
end
end Erdos287
