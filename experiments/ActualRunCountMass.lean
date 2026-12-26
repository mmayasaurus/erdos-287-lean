import ActualRunChain
open scoped BigOperators
namespace Erdos287
/-- Run count alone bounds the fixed-cardinality mass margin in both
directions. Index witnesses are constructed from the actual list. -/
theorem actual_run_count_mass (a b : ℕ) (ys : List ℕ) (r : ℕ)
    (ha : 0 < a) (hp : ∀ d∈a::ys,0 < d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (hb : 3≤b)
    (hr : r≤(unitRunStarts (a::ys).toFinset 0 b).card) :
    sizeMinMass a b (a::ys).length+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤unitSum (a::ys)
      ∧ unitSum (a::ys)+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((b-1:ℕ):ℚ)*((b-2:ℕ):ℚ))≤sizeMaxMass a b (a::ys).length := by
  classical
  let R := unitRunStarts (a::ys).toFinset 0 b
  let I := (Finset.univ : Finset (Fin (a::ys).length)).filter (fun i=>(a::ys)[i.val]∈R)
  let g : Fin (a::ys).length → ℕ := fun i=>(a::ys)[i.val]
  have hsub : R⊆I.image g := by
    intro d hd
    have hm : d∈a::ys := by simpa using (Finset.mem_filter.mp hd).2.1
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    exact Finset.mem_image.mpr ⟨⟨i,hi⟩,by simp [I,g,he,hd],he⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le (s:=I) (f:=g))
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (hr.trans hcard)
  let f := T.orderEmbOfFin hTc
  apply actual_run_chain_mass a b ys r ha hp hg hm hb f f.strictMono
  intro j
  exact (Finset.mem_filter.mp (hT (T.orderEmbOfFin_mem hTc j))).2
#print axioms actual_run_count_mass
end Erdos287
