import DyadicPartnerSquareRoot
import StrongPartnerWindowBudget
open scoped BigOperators
namespace Erdos287
/-- Actual dyadic partners with arbitrary bad-site exclusion.
The size of each window amplifies the allowable exception
budget, and all selected partners are strictly below the layer. -/
theorem dyadic_partner_pruned_family (J Bad:Finset ℕ) (Q s W Y H:ℕ)
    (hs:0<s)(hQ:0<Q)(hW:0<W)(hsm:boundedPrimePowers s Y)
    (hJ:∀ q∈J,W≤q∧q≤2*W)
    (hlarge:16≤Q*W)
    (hbuf:Y*(4*Nat.sqrt (Q*W)+2*H+10)<Q)
    (hgap:2*Nat.sqrt (Q*W)*(2*H+2)<Q):
    ∃ G⊆J,∃ f:ℕ → ℕ,∃ L:ℕ,
      H*(J.card-G.card)≤Bad.card∧
      2*L<Q*s∧L≤s*Nat.sqrt (Q*W)*(2*H+2)∧
      (∀ q∈G,Q*(s*q)<f q∧f q≤Q*(s*q)+L∧f q%2=0∧f q∉Bad∧
        ∀ p:ℕ,p.Prime → p^((f q).factorization p)<Q)∧
      Set.InjOn (fun q=>(Q*(s*q),f q)) G∧
      (↑(G.image (fun q=>(Q*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) := by
  classical
  obtain ⟨k,T,hk,hdt,hYT,hkQ,hT⟩:=dyadic_partner_scale Q W H Y hW hQ hlarge hbuf
  let L:=s*2^k*(2*H+2)
  have hL:s*2^k*(2*H+2)≤s*Nat.sqrt (Q*W)*(2*H+2):=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkQ)
  have hsep:2*L<Q*s:=by
    have hh:=Nat.mul_lt_mul_of_pos_right hgap hs
    dsimp [L]
    nlinarith only [hh,hL]
  have hex:∀ q∈J,∃ V:Finset ℕ,V.card=H∧∀ x∈V,
    Q*(s*q)<x∧x≤Q*(s*q)+L∧x%2=0∧∀ p:ℕ,p.Prime → p^(x.factorization p)<Q:=by
    intro q hq
    obtain ⟨V,hV,h⟩:=dyadic_partner_grid_choices Q s q Y k T H hs hk hsm (hT q (hJ q hq).1 (hJ q hq).2) hdt hYT
    refine ⟨V,hV,?_⟩
    intro x hx
    simpa only [L,mul_left_comm Q s q] using h x hx
  choose V hVc hV using hex
  let P:=fun q:ℕ=>if h:q∈J then V q h else ∅
  have hP:∀ q∈J,(P q).card=H:=by intro q hq;simpa [P,hq] using hVc q hq
  have hgeom:∀ q∈J,∀ x∈P q,Q*(s*q)<x∧x≤Q*(s*q)+L∧x%2=0∧∀ p:ℕ,p.Prime → p^(x.factorization p)<Q:=by
    intro q hq x hx
    exact hV q hq x (by simpa [P,hq] using hx)
  let G:=J.filter (fun q=>(P q\Bad).Nonempty)
  have hG:G⊆J:=Finset.filter_subset _ _
  have hcharge:=strong_partner_window_budget J Bad Q s L H hsep P (fun q hq=>(hP q hq).ge)
    (fun q hq x hx=>⟨(hgeom q hq x hx).2.1,by have hh:=(hgeom q hq x hx).1;omega⟩)
  have hcount:H*(J.card-G.card)≤Bad.card:=by
    have hh:=Finset.card_filter_add_card_filter_not (s:=J) (p:=fun q=>(P q\Bad).Nonempty)
    have he:J.card-G.card=(J.filter (fun q=>¬(P q\Bad).Nonempty)).card:=by dsimp [G];omega
    rw [he];exact hcharge
  have hf:∀ q∈G,∃ x∈P q,x∉Bad:=by
    intro q hq
    obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hq).2
    exact ⟨x,(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  choose g hg hgb using hf
  let f:ℕ → ℕ:=fun q=>if h:q∈G then g q h else 0
  have hgood:∀ q∈G,Q*(s*q)<f q∧f q≤Q*(s*q)+L∧f q%2=0∧f q∉Bad∧
        ∀ p:ℕ,p.Prime → p^((f q).factorization p)<Q:=by
    intro q hq
    have hh:=hgeom q (hG hq) (g q hq) (hg q hq)
    simpa [f,hq] using And.intro hh.1 (And.intro hh.2.1 (And.intro hh.2.2.1 (And.intro (hgb q hq) hh.2.2.2)))
  obtain ⟨hinj,hdis⟩:=mixed_column_partner_disjoint G Q s L f hQ hs hsep
    (fun q hq=>⟨(hgood q hq).2.1,by have hh:=(hgood q hq).1;omega⟩)
  have he:∀ q∈G,(min (Q*(s*q)) (f q),max (Q*(s*q)) (f q))=(Q*(s*q),f q):=by
    intro q hq
    have hh:Q*(s*q)≤f q:=(hgood q hq).1.le
    simp [min_eq_left hh,max_eq_right hh]
  refine ⟨G,hG,f,L,hcount,hsep,hL,hgood,?_,?_⟩
  · intro q hq r hr hh
    apply hinj hq hr
    change (min (Q*(s*q)) (f q),max (Q*(s*q)) (f q))=(min (Q*(s*r)) (f r),max (Q*(s*r)) (f r))
    rw [he q hq,he r hr]
    exact hh
  · have hh:G.image (fun q=>(min (Q*(s*q)) (f q),max (Q*(s*q)) (f q)))=G.image (fun q=>(Q*(s*q),f q)):=Finset.image_congr he
    rwa [←hh]
#print axioms dyadic_partner_pruned_family
end Erdos287
