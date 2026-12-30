import CompactDemandRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- In a minimal infeasible demand, every single deletion has a
completion avoiding that deleted site. Distinct demanded weights
modulo m require distinct complementary subsets. -/
theorem minimal_demand_rank_bound {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ)
    (hD:D⊆R) (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ d∈S,w d)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x)
    (hinj:Set.InjOn (fun d=>w d%m) D):
    D.card≤2^(R.card-D.card) := by
  classical
  have hwit:∀ d∈D,∃ T⊆R\D,m∣(∑ x∈D.erase d,w x)+(∑ x∈T,w x):=by
    intro d hd
    obtain ⟨S,hS,hDS,h⟩:=hmin d hd
    have hn:d∉S:=by
      intro hmem
      apply hbad
      refine ⟨S,hS,?_,h⟩
      intro x hx
      by_cases he:x=d
      · exact he ▸ hmem
      · exact hDS (Finset.mem_erase.mpr ⟨he,hx⟩)
    have hD':D.erase d⊆R:=(Finset.erase_subset _ _).trans hD
    obtain ⟨T,hT,hq⟩:=(demand_completion_iff R (D.erase d) w m hD').mp ⟨S,hS,hDS,h⟩
    -- This existential may include the deleted site, but that
    -- would produce a forbidden completion of all of D.
    have hdn:d∉T:=by
      intro hmem
      apply hbad
      have hdis:Disjoint (D.erase d) T:=Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp (hT hy)).2 hx)
      refine ⟨D.erase d∪T,Finset.union_subset hD' (hT.trans Finset.sdiff_subset),?_,?_⟩
      · intro x hx
        by_cases he:x=d
        · exact Finset.mem_union_right _ (he ▸ hmem)
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he,hx⟩)
      · rw [Finset.sum_union hdis];exact hq
    refine ⟨T,?_,hq⟩
    intro x hx
    obtain ⟨hxR,hxD⟩:=Finset.mem_sdiff.mp (hT hx)
    refine Finset.mem_sdiff.mpr ⟨hxR,?_⟩
    intro hh
    by_cases he:x=d
    · exact hdn (he ▸ hx)
    · exact hxD (Finset.mem_erase.mpr ⟨he,hh⟩)
  have hwit':∀ d: {d // d∈D},∃ T:Finset α,T⊆R\D ∧ m∣(∑ x∈D.erase d.1,w x)+(∑ x∈T,w x):=fun d=>hwit d.1 d.2
  choose T hT hdiv using hwit'
  have hm:∀ d:{d // d∈D}, (∑ x∈D,w x)+(∑ x∈T d,w x) ≡ w d.1 [MOD m]:=by
    intro d
    have he: (∑ x∈D.erase d.1,w x)+w d.1=∑ x∈D,w x:=Finset.sum_erase_add D w d.2
    have hh: (∑ x∈D.erase d.1,w x)+(∑ x∈T d,w x) ≡ 0 [MOD m]:=Nat.modEq_zero_iff_dvd.mpr (hdiv d)
    have hq:=hh.add_right (w d.1)
    simpa only [Nat.zero_add,Nat.add_zero,←he,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hq
  let f : {d // d∈D} → Finset α := T
  have hi:Function.Injective f:=by
    intro a b hab
    apply Subtype.ext
    apply hinj a.2 b.2
    have h1:=hm a
    have h2:=hm b
    change T a=T b at hab
    rw [hab] at h1
    exact h1.symm.trans h2
  have hsub:∀ d∈D.attach, f d∈(R\D).powerset:=fun d _=>Finset.mem_powerset.mpr (hT d)
  have hs:D.attach.image f⊆(R\D).powerset:=by
    intro x hx
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hx
    exact hsub d hd
  have hh:=Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_attach,Finset.card_powerset,Finset.card_sdiff_of_subset hD] at hh
  exact hh
#print axioms minimal_demand_rank_bound
end Erdos287
