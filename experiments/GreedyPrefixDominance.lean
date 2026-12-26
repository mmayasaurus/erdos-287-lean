import GreedyPrefixPack
open scoped BigOperators
namespace GreedyPrefixPack

def preSites (S : Finset ℕ) (t : ℕ) : Finset ℕ := S.filter (fun n=>n≤t)

theorem prefix_card_at_least (U : Finset ℕ) (h : ℕ) (g : Fin h→ℕ)
    (hg : pack U h g) (S : Finset ℕ) (hS : S⊆U)
    (hind : ∀ n∈S,n+1∉S) (t : ℕ)
    (hdom : ∀ k (y : Fin k→ℕ),pack U k y → ∀ i : Fin h,∀ hi:i.val < k,g i≤y ⟨i.val,hi⟩) :
    min h (preSites S t).card≤(preSites (sites g) t).card := by
  classical
  let P := preSites S t
  have hPS : P⊆S := Finset.filter_subset _ _
  have hPind : ∀ n∈P,n+1∉P := fun n hn hh=>hind n (hPS hn) (hPS hh)
  obtain ⟨y,hy,he⟩ := independent_pack U P (hPS.trans hS) hPind
  let m := min h P.card
  let f : Fin m→ℕ := fun i=>g ⟨i.val,lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
  have hsub : Finset.univ.image f⊆preSites (sites g) t := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    let j : Fin h := ⟨i.val,lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
    have hj : j.val < P.card := lt_of_lt_of_le i.isLt (min_le_right _ _)
    have hh := hdom P.card y hy j hj
    have hy' : y ⟨j.val,hj⟩∈P := by
      have hh : y ⟨j.val,hj⟩∈sites y := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
      exact (Finset.ext_iff.mp he _).mp hh
    have ht := (Finset.mem_filter.mp hy').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hh.trans ht⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh := (pack_strict U h g hg).injective he
    exact Fin.ext (congrArg (fun i : Fin h=>i.val) hh)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hc
  exact hc
#print axioms prefix_card_at_least

/-- There exists an actual fixed-size independent set dominating
the preSites count of every independent set, capped at its size. -/
theorem greedy_site_prefix (U : Finset ℕ) (h : ℕ)
    (hfeas : ∃ S⊆U,S.card=h ∧ ∀ n∈S,n+1∉S) :
    ∃ G⊆U,G.card=h ∧ (∀ n∈G,n+1∉G) ∧
      ∀ S⊆U,(∀ n∈S,n+1∉S) → ∀ t,min h (preSites S t).card≤(preSites G t).card := by
  obtain ⟨S,hS,hc,hi⟩ := hfeas
  obtain ⟨x,hx,_⟩ := independent_pack U S hS hi
  have hf : ∃ x:Fin h→ℕ,pack U h x := by rw [←hc];exact ⟨x,hx⟩
  obtain ⟨g,hg,hd⟩ := min_pack_exists U h hf
  refine ⟨sites g,pack_sites_subset U h g hg,pack_sites_card U h g hg,pack_sites_independent U h g hg,?_⟩
  intro T hT hTi t
  exact prefix_card_at_least U h g hg T hT hTi t hd
#print axioms greedy_site_prefix
end GreedyPrefixPack
