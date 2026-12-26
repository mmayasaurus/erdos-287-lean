import HighRowContact
open scoped BigOperators
namespace Erdos287

/-- Within a bounded interval, one residue class has at most
floor(M/P)+1 representatives. Quotient injection requires no
enumeration of the interval. -/
theorem residue_class_card_bound (C:Finset ℕ) (M P r:ℕ)
    (hp:0<P) (hC:∀ n∈C,n≤M ∧ n%P=r) :
    C.card≤M/P+1 := by
  classical
  have hsub:C.image (fun i=>i/P)⊆Finset.range (M/P+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hC j hj).1))
  have hinj:Set.InjOn (fun i:ℕ=>i/P) C := by
    intro i hi j hj he
    have h1:=Nat.div_add_mod i P
    have h2:=Nat.div_add_mod j P
    have hmod: i%P=j%P := (hC i hi).2.trans (hC j hj).2.symm
    change i/P=j/P at he
    rw [he,hmod] at h1
    omega
  have h:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj,Finset.card_range] at h

/-- Opposite-row adjacency occupies one CRT class per direction,
and at most two classes overall. Valid at every product scale. -/
theorem coprime_contact_period_budget (P Q M:ℕ) (C:Finset ℕ)
    (hP:0<P) (hQ:0<Q) (hc:P.Coprime Q)
    (hC:∀ n∈C,n≤M ∧ P∣n ∧ (Q∣n+1 ∨ Q∣n-1))
    (hpos:∀ n∈C,0<n) :
    C.card≤2*(M/(P*Q)+1) := by
  classical
  let L:=C.filter (fun n=>Q∣n+1)
  let R:=C.filter (fun n=>Q∣n-1)
  have hcover:C⊆L∪R := by
    intro n hn
    rcases (hC n hn).2.2 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,h⟩)
  have hL:L.card≤M/(P*Q)+1 := by
    by_cases h:L.Nonempty
    · obtain ⟨r,hr⟩:=h
      apply residue_class_card_bound L M (P*Q) (r%(P*Q)) (Nat.mul_pos hP hQ)
      intro n hn
      have hnC: n∈C:=(Finset.mem_filter.mp hn).1
      have hrC: r∈C:=(Finset.mem_filter.mp hr).1
      refine ⟨(hC n hnC).1,?_⟩
      have h1:n≡r [MOD P]:=(Nat.modEq_zero_iff_dvd.mpr (hC n hnC).2.1).trans (Nat.modEq_zero_iff_dvd.mpr (hC r hrC).2.1).symm
      have h2:n+1≡r+1 [MOD Q]:=(Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hn).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hr).2).symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,Nat.ModEq.add_right_cancel' 1 h2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]; exact Nat.zero_le _
  have hR:R.card≤M/(P*Q)+1 := by
    by_cases h:R.Nonempty
    · obtain ⟨r,hr⟩:=h
      apply residue_class_card_bound R M (P*Q) (r%(P*Q)) (Nat.mul_pos hP hQ)
      intro n hn
      have hnC: n∈C:=(Finset.mem_filter.mp hn).1
      have hrC: r∈C:=(Finset.mem_filter.mp hr).1
      refine ⟨(hC n hnC).1,?_⟩
      have h1:n≡r [MOD P]:=(Nat.modEq_zero_iff_dvd.mpr (hC n hnC).2.1).trans (Nat.modEq_zero_iff_dvd.mpr (hC r hrC).2.1).symm
      have h2:n-1≡r-1 [MOD Q]:=(Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hn).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hr).2).symm
      have h3 := h2.add_right 1
      rw [Nat.sub_add_cancel (hpos n hnC),Nat.sub_add_cancel (hpos r hrC)] at h3
      exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h3⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]; exact Nat.zero_le _
  have h:=(Finset.card_le_card hcover).trans (Finset.card_union_le L R)
  omega

/-- Actual omitted sites in a previous row can block only two
neighbors apiece, and the CRT bound supplies an independent cap. -/
theorem prior_row_block_budget (P Q M:ℕ) (F C:Finset ℕ)
    (hP:0<P) (hQ:0<Q) (hc:P.Coprime Q)
    (hF:∀ n∈F,Q∣n)
    (hC:∀ n∈C,0<n ∧ n≤M ∧ P∣n)
    (hblock:∀ n∈C,n+1∈F ∨ n-1∈F) :
    C.card≤min (2*F.card) (2*(M/(P*Q)+1)) := by
  classical
  apply le_min
  · have hsub:C⊆(F.image (fun n=>n-1))∪(F.image (fun n=>n+1)) := by
      intro n hn
      rcases hblock n hn with h|h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n+1,h,by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-1,h,by have hh:0<n:=(hC n hn).1; omega⟩)
    have h:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1:(F.image (fun n=>n-1)).card≤F.card:=Finset.card_image_le
    have h2:(F.image (fun n=>n+1)).card≤F.card:=Finset.card_image_le
    omega
  · apply coprime_contact_period_budget P Q M C hP hQ hc
    · intro n hn
      exact ⟨(hC n hn).2.1,(hC n hn).2.2,(hblock n hn).imp (hF _) (hF _)⟩
    · exact fun n hn=>(hC n hn).1
#print axioms residue_class_card_bound
#print axioms coprime_contact_period_budget
#print axioms prior_row_block_budget
end Erdos287
