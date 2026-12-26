import JointHighSupportBudget
open scoped BigOperators
namespace Erdos287

/-- All lower-layer repair candidates can be made invisible to
other watched primes. High omissions from the same prime cannot
be adjacent; only the other prime rows need be counted. -/
theorem joint_layer_available (S F G P:Finset ℕ) (Q:ℕ→ℕ) (d M:ℕ)
    (hS:∀ n∈S,0<n ∧ n≤M ∧ d∣n)
    (hd:1<d) (hQ:∀ p∈P,0<Q p ∧ d.Coprime (Q p))
    (hF:∀ n∈F,d∣n ∨ ∃ p∈P,Q p∣n)
    (hcard:(∑ p∈P,2*(M/(d*Q p)+1))+2*G.card<S.card) :
    ∃ n∈S,n-1∉F∪G ∧ n+1∉F∪G := by
  classical
  let B:=S.filter (fun n=>n-1∈F ∨ n+1∈F)
  let C:=S.filter (fun n=>n-1∈G ∨ n+1∈G)
  have hB:B.card≤∑ p∈P,2*(M/(d*Q p)+1):=by
    apply joint_high_contact_budget B P Q d M (by omega) hQ
      (fun n hn=>hS n (Finset.mem_filter.mp hn).1)
    intro n hn
    have hdN: d∣n:=(hS _ (Finset.mem_filter.mp hn).1).2.2
    have hnp:0<n:=(hS _ (Finset.mem_filter.mp hn).1).1
    rcases (Finset.mem_filter.mp hn).2 with hl|hr
    · rcases hF _ hl with hh|hh
      · have h1:d∣n-(n-1):=Nat.dvd_sub hdN hh
        have he:n-(n-1)=1:=by omega
        rw [he] at h1
        exact False.elim ((not_le_of_gt hd) (Nat.le_of_dvd (by decide) h1))
      · obtain ⟨p,hp,hq⟩:=hh
        exact ⟨p,hp,Or.inl hq⟩
    · rcases hF _ hr with hh|hh
      · have h1:d∣n+1-n:=Nat.dvd_sub hh hdN
        simp at h1
        omega
      · obtain ⟨p,hp,hq⟩:=hh
        exact ⟨p,hp,Or.inr hq⟩
  have hC:C.card≤2*G.card:=by
    have hs:C⊆(G.image (fun n=>n-1))∪(G.image (fun n=>n+1)):=by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with hl|hr
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-1,hl,by have :=(hS n (Finset.mem_filter.mp hn).1).1;omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n+1,hr,by omega⟩)
    have hh:=(Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h1:(G.image (fun n=>n-1)).card≤G.card:=Finset.card_image_le
    have h2:(G.image (fun n=>n+1)).card≤G.card:=Finset.card_image_le
    omega
  have hnot:¬S⊆B∪C:=by
    intro h
    have hh:=(Finset.card_le_card h).trans (Finset.card_union_le B C)
    omega
  obtain ⟨n,hn,hnbc⟩:=Finset.not_subset.mp hnot
  refine ⟨n,hn,?_,?_⟩
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact hnbc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,Or.inl h⟩))
    · exact hnbc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,Or.inl h⟩))
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact hnbc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,Or.inr h⟩))
    · exact hnbc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,Or.inr h⟩))
#print axioms joint_layer_available
end Erdos287
