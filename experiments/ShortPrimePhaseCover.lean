import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Overlapping good start blocks can be counted without greedy
subselection: an edge lies in at most h+1 such double-scale blocks. -/
theorem double_scale_edge_fiber (E T:Finset ℕ) (h:ℕ) (f:ℕ→ℕ)
    (hf:∀ t∈T,f t∈E ∧ 2*t≤f t ∧ f t≤2*t+2*h) :
    T.card≤E.card*(h+1) := by
  classical
  let R:=fun e=>T.filter (fun t=>f t=e)
  have hc:T⊆E.biUnion R:=by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨f t,(hf t ht).1,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  have hR:∀ e∈E,(R e).card≤h+1:=by
    intro e he
    have hsub:R e⊆Finset.Icc (e/2-h) (e/2):=by
      intro t ht
      obtain ⟨hT,heq⟩:=Finset.mem_filter.mp ht
      obtain ⟨_,hl,hu⟩:=hf t hT
      rw [heq] at hl hu
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hh:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hh
    omega
  calc
    _≤(E.biUnion R).card:=Finset.card_le_card hc
    _≤∑ e∈E,(R e).card:=Finset.card_biUnion_le
    _≤∑ _e∈E,(h+1):=Finset.sum_le_sum hR
    _=_:=by simp

/-- Good starts transfer to the same physical block; their
bad-start overhead is the sum of the two exceptional-start
sets even when those sets coincide. -/
theorem double_scale_good_starts (T E1 E2:Finset ℕ)
    (P Q:ℕ→Prop) [DecidablePred P] [DecidablePred Q]
    (hp:∀ t∈T,¬P t→t∈E1) (hq:∀ t∈T,¬Q t→2*t+1∈E2) :
    T.card≤(T.filter (fun t=>P t ∧ Q t)).card+E1.card+E2.card := by
  classical
  let A:=T.filter (fun t=>¬P t)
  let B:=T.filter (fun t=>¬Q t)
  let G:=T.filter (fun t=>P t ∧ Q t)
  have hsub:T⊆G∪(A∪B):=by
    intro t ht
    by_cases h1:P t <;> by_cases h2:Q t <;> simp [G,A,B,ht,h1,h2]
  have hA:A.card≤E1.card:=Finset.card_le_card (fun t ht=>hp t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)
  have hB:B.card≤E2.card:=by
    have hc:(B.image (fun t=>2*t+1))⊆E2:=by
      intro e he
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp he
      exact hq t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
    have hh:=Finset.card_le_card hc
    rw [Finset.card_image_of_injective _ (fun a b h=>by omega)] at hh
    exact hh
  have hh:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu:=Finset.card_union_le A B
  change T.card≤G.card+E1.card+E2.card
  omega

/-- Quantitative phase bound from the two prime-start exception
counts and overlapping edge cover. It requires the arithmetic
phase implication separately, not a prime-pair correlation. -/
theorem double_scale_phase_budget (T E1 E2 W:Finset ℕ) (h:ℕ)
    (P Q:ℕ→Prop) [DecidablePred P] [DecidablePred Q]
    (hp:∀ t∈T,¬P t→t∈E1) (hq:∀ t∈T,¬Q t→2*t+1∈E2)
    (hgood:∀ t∈T,P t→Q t→∃ e∈W,2*t≤e ∧ e≤2*t+2*h) :
    T.card≤W.card*(h+1)+E1.card+E2.card := by
  classical
  let G:=T.filter (fun t=>P t∧Q t)
  have he:∀ t∈G,∃ e∈W,2*t≤e ∧ e≤2*t+2*h:=by
    intro t ht
    obtain ⟨hT,hP,hQ⟩:=Finset.mem_filter.mp ht
    exact hgood t hT hP hQ
  let f:ℕ→ℕ:=fun t=>if ht:t∈G then Classical.choose (he t ht) else 0
  have hf:∀ t∈G,f t∈W ∧ 2*t≤f t ∧ f t≤2*t+2*h:=by
    intro t ht
    simp only [f,dif_pos ht]
    exact Classical.choose_spec (he t ht)
  have hh:=double_scale_edge_fiber W G h f hf
  have gg:=double_scale_good_starts T E1 E2 P Q hp hq
  change T.card≤G.card+E1.card+E2.card at gg
  omega
#print axioms double_scale_edge_fiber
#print axioms double_scale_good_starts
#print axioms double_scale_phase_budget
end Erdos287
