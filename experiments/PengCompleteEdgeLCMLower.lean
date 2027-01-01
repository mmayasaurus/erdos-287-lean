import PengTranslationHeightObstruction
namespace Erdos287
/-- A sharper lower bound uses the actual edge period rather
than all gap sizes up to H. This separates a construction's
height and CRT overhead, and detects impossible designs before
searching for a translation. -/
theorem peng_complete_edge_actual_period_lower (A:Finset ℕ) (H:ℕ)
    (hmax:∀ a∈A,a≤H) (hn:A.Nonempty)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    2^(A.card-1)≤((A×ˢA).filter (fun e=>e.1<e.2)).lcm (fun e=>e.2-e.1)+H := by
  let E:=(A×ˢA).filter (fun e=>e.1<e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈E,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic E a d hD).mpr hpair
  have hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a:=by
    intro x hx y hy hlt
    exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)
  exact (peng_translated_clique_height A u H hu hmax hn hdiv).trans (Nat.add_le_add_right hU H)
#print axioms peng_complete_edge_actual_period_lower
end Erdos287
