import JointLayerInvariant
open scoped BigOperators
namespace Erdos287

/-- A processed-layer set is exactly the disjoint collection
of the valuation intervals at the tracked primes. -/
theorem processed_layer_card_eq (P:Finset ℕ) (h k:ℕ→ℕ) :
    (processedLayerSet P h k).card=∑ p∈P,(Finset.Ioo (k p) (h p)).card := by
  classical
  unfold processedLayerSet
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_image_of_injOn (fun a ha b hb he=>congrArg Prod.snd he)
  · intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hn
    obtain ⟨j,hj,hf⟩:=Finset.mem_image.mp hm
    exact hne (congrArg Prod.fst (he.trans hf.symm))

/-- An injective assignment of removed sites to processed layers
gives the local logarithmic budget. -/
theorem assigned_processed_budget (G P:Finset ℕ) (h k:ℕ→ℕ) (f:ℕ→ℕ×ℕ) (M d:ℕ)
    (hd:0<d) (hp:∀ p∈P,1<p)
    (hM:∀ p∈P,∀ j,k p<j→j<h p→d≤p^j ∧ p^j≤M)
    (hG:∀ n∈G,f n∈processedLayerSet P h k)
    (hi:Set.InjOn f G) :
    G.card≤P.card*(Nat.log 2 (M/d)+1) := by
  have hsub:G.image f⊆processedLayerSet P h k:=by
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact hG m hm
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi,processed_layer_card_eq] at hc
  apply hc.trans
  apply descending_family_layer_count P (fun p=>Finset.Ioo (k p) (h p)) d M hd hp
  intro p hp j hj
  obtain ⟨hl,hu⟩:=Finset.mem_Ioo.mp hj
  exact hM p hp j hl hu
#print axioms processed_layer_card_eq
#print axioms assigned_processed_budget
end Erdos287
