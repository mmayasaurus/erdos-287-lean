import HighMaskMinimal
open scoped BigOperators
namespace Erdos287

noncomputable def clearSites (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  S.filter (fun n=>ClearSite S a b n)

/-- Every non-clear interior selected site has an immediately
    adjacent omitted site. The boundary costs at most two. -/
theorem selected_clear_cover (S : Finset ℕ) (a b : ℕ)
    (hS:S⊆Finset.Icc a b) :
    S⊆ (clearSites S a b ∪ {a,b}) ∪
      ((Finset.Icc a b\S).image (fun n=>n+1) ∪
       (Finset.Icc a b\S).image (fun n=>n-1)) := by
  classical
  intro n hn
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (hS hn)
  by_cases he:n=a ∨ n=b
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using he))
  have hi : a<n ∧ n<b := by omega
  by_cases h1:n-1∈S
  · by_cases h2:n+1∈S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hn,hi.1,hi.2,hn,h1,h2⟩))
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨n+1,Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h2⟩,by omega⟩
  · apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨n-1,Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩,by omega⟩

theorem selected_count_clear_budget (S : Finset ℕ) (a b : ℕ)
    (hS:S⊆Finset.Icc a b) :
    S.card≤(clearSites S a b).card+2+2*(Finset.Icc a b\S).card := by
  classical
  have hh := Finset.card_le_card (selected_clear_cover S a b hS)
  have h1 := Finset.card_union_le (clearSites S a b ∪ {a,b})
    ((Finset.Icc a b\S).image (fun n=>n+1) ∪ (Finset.Icc a b\S).image (fun n=>n-1))
  have h2 := Finset.card_union_le (clearSites S a b) {a,b}
  have h3 := Finset.card_union_le ((Finset.Icc a b\S).image (fun n=>n+1))
    ((Finset.Icc a b\S).image (fun n=>n-1))
  have h4 : ({a,b}:Finset ℕ).card≤2 := by
    calc _ ≤ ({b}:Finset ℕ).card+1 := Finset.card_insert_le _ _
         _ = 2 := by simp
  have h5 : ((Finset.Icc a b\S).image (fun n=>n+1)).card≤(Finset.Icc a b\S).card :=
    Finset.card_image_le
  have h6 : ((Finset.Icc a b\S).image (fun n=>n-1)).card≤(Finset.Icc a b\S).card :=
    Finset.card_image_le
  omega

/-- If few clear sites remain, a minimal mask has density at most 2/3
    (up to the clear site and endpoint budgets). -/
theorem selected_two_thirds (S : Finset ℕ) (a b : ℕ)
    (hS:S⊆Finset.Icc a b) :
    3*S.card≤2*(Finset.Icc a b).card+(clearSites S a b).card+2 := by
  have h := selected_count_clear_budget S a b hS
  rw [Finset.card_sdiff_of_subset hS] at h
  have hs := Finset.card_le_card hS
  omega

#print axioms selected_clear_cover
#print axioms selected_count_clear_budget
#print axioms selected_two_thirds
end Erdos287
