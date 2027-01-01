import PengWidthCliqueSharp
import PengFiniteEdgeGeneric
namespace Erdos287
/-- The exponential width obstruction is intrinsic to pairwise
gcd compatibility itself. It holds before choosing a translation
or constructing a coefficient LCM. -/
theorem peng_crt_clique_width_exponential (A:Finset ℕ) (H:ℕ)
    (hmax:∀ a∈A,a≤H) (hH:0<H)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    2^(A.card-2)≤H := by
  let E:=(A×ˢA).filter (fun e=>e.1<e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈E,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic E a d hD).mpr hpair
  apply peng_width_clique_exponential A u H hu hmax _ hH
  intro x hx y hy hlt
  exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)
#print axioms peng_crt_clique_width_exponential
end Erdos287
