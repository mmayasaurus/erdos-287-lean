import ComponentVertexFixture
open scoped BigOperators
namespace Erdos287

def haloStarts (O:Finset ℕ):Finset ℕ:=O.filter (fun x=>x-2∉O)
def omissionHalo (O:Finset ℕ):Finset ℕ:=
    (O.image (fun x=>x+1))∪(O.image (fun x=>x-1))

/-- Exact nonoverlapping decomposition of the forced halo:
every omitted site's successor plus the predecessor of each
maximal step-two chain start. -/
theorem halo_chain_decomposition (O:Finset ℕ) (hpos:∀ x∈O,2≤x):
    omissionHalo O=(O.image (fun x=>x+1))∪((haloStarts O).image (fun x=>x-1)) ∧
    Disjoint (O.image (fun x=>x+1)) ((haloStarts O).image (fun x=>x-1)):=by
  classical
  constructor
  · ext n
    simp only [omissionHalo,Finset.mem_union,Finset.mem_image,haloStarts,Finset.mem_filter]
    constructor
    · rintro (h|⟨x,hx,rfl⟩)
      · exact Or.inl h
      · by_cases h:x-2∈O
        · exact Or.inl ⟨x-2,h,by have :=hpos x hx;omega⟩
        · exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩
    · rintro (h|⟨x,⟨hx,_⟩,he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x,hx,he⟩
  · apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hm
    obtain ⟨hyO,hys⟩:=Finset.mem_filter.mp hy
    have hp:=hpos y hyO
    have he':y-2=x:=by omega
    exact hys (he' ▸ hx)

theorem halo_chain_card (O:Finset ℕ) (hpos:∀ x∈O,2≤x):
    (omissionHalo O).card=O.card+(haloStarts O).card:=by
  obtain ⟨he,hd⟩:=halo_chain_decomposition O hpos
  rw [he,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injOn (fun i _ j _ h=>by omega),
    Finset.card_image_of_injOn (by
      intro i hi j hj he
      have h1:=hpos i (Finset.mem_filter.mp hi).1
      have h2:=hpos j (Finset.mem_filter.mp hj).1
      change i-1=j-1 at he
      omega)]

/-- No double counting of neighboring sites for any weight function. -/
theorem halo_chain_weight (O:Finset ℕ) (hpos:∀ x∈O,2≤x) (w:ℕ→ℚ):
    (∑ n∈omissionHalo O,w n)=
      (∑ n∈O,w (n+1))+(∑ n∈haloStarts O,w (n-1)):=by
  obtain ⟨he,hd⟩:=halo_chain_decomposition O hpos
  rw [he,Finset.sum_union hd,
    Finset.sum_image (fun i _ j _ h=>by omega),
    Finset.sum_image (by
      intro i hi j hj he
      have h1:=hpos i (Finset.mem_filter.mp hi).1
      have h2:=hpos j (Finset.mem_filter.mp hj).1
      change i-1=j-1 at he
      omega)]

theorem halo_forced_subset (O S:Finset ℕ) (a b:ℕ)
    (hg:gapSafe S a b) (hO:∀ n∈O,a<n∧n<b∧n∉S):
    omissionHalo O⊆S:=by
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
    exact (hg.2.2 j (by have :=hO j hj;omega) (hO j hj).2.1).resolve_left (hO j hj).2.2
  · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
    have hh:=hO j hj
    have h:=hg.2.2 (j-1) (by omega) (by omega)
    rw [show j-1+1=j by omega] at h
    exact h.resolve_right hh.2.2

theorem halo_chain_mass_lower (O S:Finset ℕ) (a b:ℕ) (ha:0<a)
    (hg:gapSafe S a b) (hO:∀ n∈O,a<n∧n<b∧n∉S):
    (∑ n∈O,(1:ℚ)/(n+1:ℕ))+(∑ n∈haloStarts O,(1:ℚ)/(n-1:ℕ))≤gridMass S:=by
  rw [←halo_chain_weight O (fun n hn=>by have :=hO n hn;omega) (fun n=>(1:ℚ)/n)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (halo_forced_subset O S a b hg hO) (fun n hn _=>by positivity)

#print axioms halo_chain_card
#print axioms halo_chain_weight
#print axioms halo_chain_mass_lower
end Erdos287
