import PengTranslatedColorBudget
import PengEdgeHeightGeneric
namespace Erdos287
/-- The edge period itself must be large enough to support a
complete difference-compatible label family; this holds for
arbitrary noncoprime difference constraints. -/
theorem peng_complete_edge_period_lower (A:Finset ℕ) (H:ℕ)
    (hmax:∀ a∈A,a≤H) (hn:A.Nonempty)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    2^(A.card-1)≤Nat.lcmUpto H+H := by
  let E:=(A×ˢA).filter (fun e=>e.1<e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈E,0<d i∧d i≤H:=by
    intro i hi
    obtain ⟨hm,hlt⟩:=Finset.mem_filter.mp hi
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hm
    change 0 < i.2 - i.1 ∧ i.2 - i.1 ≤ H
    have hh:=hmax i.2 h2
    omega
  obtain ⟨u,hu,hU,hdU⟩:=peng_finite_edge_height_generic E a d H hD hpair
  have hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a:=by
    intro x hx y hy hlt
    exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)
  exact (peng_translated_clique_height A u H hu hmax hn hdiv).trans (Nat.add_le_add_right hU H)
#print axioms peng_complete_edge_period_lower
end Erdos287
