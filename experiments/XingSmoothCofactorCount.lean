import XingSmoothBinomial
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Every prime subset may have its own cofactor interval. Distinct products
are counted exactly, without any multiplicity loss. -/
theorem xing_cofactor_count (P:Finset ℕ) (r L:ℕ) (C:Finset ℕ→Finset ℕ)
    (hP:∀ p∈P,p.Prime∧L≤p)
    (hC:∀ T∈P.powersetCard r,∀ d∈C T,0<d∧d<L) :
    ∃ S:Finset ℕ,S.card=∑ T∈P.powersetCard r,(C T).card ∧
      ∀ n∈S,∃ T∈P.powersetCard r,∃ d∈C T,n=(∏ p∈T,p)*d := by
  classical
  let F:Finset (Finset ℕ×ℕ):=(P.powersetCard r).biUnion fun T=>(C T).image fun d=>(T,d)
  let f:=fun z:Finset ℕ×ℕ=>(∏ p∈z.1,p)*z.2
  have hF:∀ z∈F,z.1⊆P∧0<z.2∧z.2<L:=by
    intro z hz
    obtain ⟨T,hT,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hz
    exact ⟨(Finset.mem_powersetCard.mp hT).1,hC T hT d hd⟩
  have hcard:F.card=∑ T∈P.powersetCard r,(C T).card:=by
    dsimp [F]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)]
    · intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨e,he,heq⟩:=Finset.mem_image.mp hz'
      exact hab (congrArg Prod.fst heq).symm
  have hinj:=xing_product_cofactor_inj P L hP F hF
  refine ⟨F.image f,by rw [Finset.card_image_of_injOn hinj,hcard],?_⟩
  intro n hn
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨T,hT,hz⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hz
  exact ⟨T,hT,d,hd,rfl⟩

#print axioms xing_cofactor_count
end Erdos287
