import CompactFreeGapLift
open scoped BigOperators
namespace Erdos287.FreeLayerLift

/-- The number of candidate sites lost to an arbitrary set of omitted
neighbors is bounded by the number of omitted sites, not twice that
number, when candidate sites are at least three apart. -/
theorem protected_neighbor_loss (P:Finset ℕ) (p:ℕ) (F:Finset ℕ)
    (hp:2<p) (hP:∀ n∈P,0<n∧p∣n) :
    (P.filter (fun n=>n-1∈F∨n+1∈F)).card≤F.card := by
  classical
  let L:=P.filter (fun n=>n-1∈F∨n+1∈F)
  let f:=fun n=>if n-1∈F then n-1 else n+1
  have hsub:L.image f⊆F:=by
    intro m hm
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hm
    have hh: n-1∈F∨n+1∈F:=(Finset.mem_filter.mp hn).2
    dsimp [f]
    split_ifs with h
    · exact h
    · exact hh.resolve_left h
  have hinj:Set.InjOn f L:=by
    intro n hn m hm he
    have hnP:= (Finset.mem_filter.mp hn).1
    have hmP:= (Finset.mem_filter.mp hm).1
    obtain ⟨hn0,hnd⟩:=hP n hnP
    obtain ⟨hm0,hmd⟩:=hP m hmP
    have hgap:n≤m+2∧m≤n+2:=by
      dsimp [f] at he
      split_ifs at he <;> omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hd:p∣m-n:=Nat.dvd_sub hmd hnd
      have hle:=Nat.le_of_dvd (by omega : 0<m-n) hd
      omega
    · have hd:p∣n-m:=Nat.dvd_sub hnd hmd
      have hle:=Nat.le_of_dvd (by omega : 0<n-m) hd
      omega
  have h:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj] at h

/-- If membership in a finite pool is restricted only by omitted
neighbors, enough candidates survive whenever their excess count
over p-1 dominates the number of holes. -/
theorem protected_neighbor_surplus (P:Finset ℕ) (p:ℕ) (F:Finset ℕ)
    (hp:2<p) (hP:∀ n∈P,0<n∧p∣n)
    (hcard:p+F.card≤P.card+1) :
    p≤(P.filter (fun n=>n-1∉F∧n+1∉F)).card+1 := by
  have hl:=protected_neighbor_loss P p F hp hP
  have hs:=Finset.card_filter_add_card_filter_not (s:=P) (p:=fun n=>n-1∈F∨n+1∈F)
  simp only [not_or] at hs
  omega

#print axioms protected_neighbor_loss
#print axioms protected_neighbor_surplus

/-- A sharper bound on contacts with a single coprime earlier row:
each sign occupies one residue class modulo the product. The
omission count cap remains independent of the product-scale cap. -/
theorem compact_residue_card_bound (C:Finset ℕ) (M P r:ℕ)
    (hp:0<P) (hC:∀ n∈C,n≤M∧n%P=r):C.card≤M/P+1 := by
  classical
  have hs:C.image (fun n=>n/P)⊆Finset.range (M/P+1):=by
    intro x hx
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hC n hn).1))
  have hi:Set.InjOn (fun n=>n/P) C:=by
    intro n hn m hm he
    have h1:=Nat.div_add_mod n P
    have h2:=Nat.div_add_mod m P
    have hmod:n%P=m%P:=(hC n hn).2.trans (hC m hm).2.symm
    change n/P=m/P at he
    rw [he,hmod] at h1
    omega
  have h:=Finset.card_le_card hs
  rwa [Finset.card_image_of_injOn hi,Finset.card_range] at h

theorem prime_row_neighbor_loss (P F:Finset ℕ) (p q M:ℕ)
    (hp:2<p) (hq:0<q) (hc:p.Coprime q)
    (hP:∀ d∈P,0<d∧p∣d∧d≤M) (hF:∀ d∈F,q∣d) :
    (P.filter (fun n=>n-1∈F∨n+1∈F)).card≤min F.card (2*(M/(p*q)+1)) := by
  classical
  apply le_min
  · exact protected_neighbor_loss P p F hp (fun d hd=>⟨(hP d hd).1,(hP d hd).2.1⟩)
  · let L:=P.filter (fun n=>n-1∈F)
    let R:=P.filter (fun n=>n+1∈F)
    have hL:L.card≤M/(p*q)+1:=by
      by_cases hn:L.Nonempty
      · obtain ⟨r,hr⟩:=hn
        apply compact_residue_card_bound L M (p*q) (r%(p*q)) (Nat.mul_pos (by omega) hq)
        intro n hn
        have hnP: n∈P:=(Finset.mem_filter.mp hn).1
        have hrP: r∈P:=(Finset.mem_filter.mp hr).1
        refine ⟨(hP n hnP).2.2,?_⟩
        have h1:n≡r [MOD p]:=(Nat.modEq_zero_iff_dvd.mpr (hP n hnP).2.1).trans (Nat.modEq_zero_iff_dvd.mpr (hP r hrP).2.1).symm
        have h2:n-1≡r-1 [MOD q]:=(Nat.modEq_zero_iff_dvd.mpr (hF _ (Finset.mem_filter.mp hn).2)).trans (Nat.modEq_zero_iff_dvd.mpr (hF _ (Finset.mem_filter.mp hr).2)).symm
        have h3:=h2.add_right 1
        rw [Nat.sub_add_cancel (hP n hnP).1,Nat.sub_add_cancel (hP r hrP).1] at h3
        exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h3⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]; exact Nat.zero_le _
    have hR:R.card≤M/(p*q)+1:=by
      by_cases hn:R.Nonempty
      · obtain ⟨r,hr⟩:=hn
        apply compact_residue_card_bound R M (p*q) (r%(p*q)) (Nat.mul_pos (by omega) hq)
        intro n hn
        have hnP: n∈P:=(Finset.mem_filter.mp hn).1
        have hrP: r∈P:=(Finset.mem_filter.mp hr).1
        refine ⟨(hP n hnP).2.2,?_⟩
        have h1:n≡r [MOD p]:=(Nat.modEq_zero_iff_dvd.mpr (hP n hnP).2.1).trans (Nat.modEq_zero_iff_dvd.mpr (hP r hrP).2.1).symm
        have h2:n+1≡r+1 [MOD q]:=(Nat.modEq_zero_iff_dvd.mpr (hF _ (Finset.mem_filter.mp hn).2)).trans (Nat.modEq_zero_iff_dvd.mpr (hF _ (Finset.mem_filter.mp hr).2)).symm
        exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,Nat.ModEq.add_right_cancel' 1 h2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]; exact Nat.zero_le _
    have hsub:P.filter (fun n=>n-1∈F∨n+1∈F)⊆L∪R:=by
      intro n hn
      obtain ⟨hnP,hh⟩:=Finset.mem_filter.mp hn
      rcases hh with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnP,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnP,h⟩)
    have hh:=(Finset.card_le_card hsub).trans (Finset.card_union_le L R)
    omega

#print axioms prime_row_neighbor_loss

/-- Summing only row-specific contact budgets, rather than all
omitted sites, controls the loss in a candidate pool. -/
theorem aggregate_neighbor_loss (P:Finset ℕ) (p M:ℕ) (I:Finset ℕ) (F:ℕ→Finset ℕ)
    (hp:2<p)
    (hP:∀ d∈P,0<d∧p∣d∧d≤M)
    (hQ:∀ q∈I,0<q∧p.Coprime q)
    (hF:∀ q∈I,∀ d∈F q,q∣d) :
    (P.filter (fun n=>n-1∈I.biUnion F∨n+1∈I.biUnion F)).card≤
      ∑ q∈I,min (F q).card (2*(M/(p*q)+1)) := by
  classical
  let C:=fun q=>P.filter (fun n=>n-1∈F q∨n+1∈F q)
  have hsub:(P.filter (fun n=>n-1∈I.biUnion F∨n+1∈I.biUnion F))⊆I.biUnion C:=by
    intro n hn
    obtain ⟨hP,hh⟩:=Finset.mem_filter.mp hn
    rcases hh with h|h
    · obtain ⟨q,hq,hh⟩:=Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hP,Or.inl hh⟩⟩
    · obtain ⟨q,hq,hh⟩:=Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hP,Or.inr hh⟩⟩
  calc
    _≤(I.biUnion C).card:=Finset.card_le_card hsub
    _≤∑ q∈I,(C q).card:=Finset.card_biUnion_le
    _≤_:=Finset.sum_le_sum (fun q hq=>prime_row_neighbor_loss P (F q) p q M hp (hQ q hq).1 (hQ q hq).2 hP (hF q hq))

#print axioms aggregate_neighbor_loss
end Erdos287.FreeLayerLift
