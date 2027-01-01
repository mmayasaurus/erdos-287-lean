import PengStrictWidthAllLarge
import PengFiniteEdgeGeneric
namespace Erdos287
/-- Strict all-size width lower bound under only pairwise gcd
compatibility, no translation witness or primality assumed. -/
theorem peng_crt_strict_width_all_large (A:Finset ℕ) (H:ℕ)
    (hH:0<H) (hmax:∀ a∈A,a≤H) (hcard:8≤A.card)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    2^(A.card-2)<H := by
  let E:=(A×ˢA).filter (fun e=>e.1<e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈E,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic E a d hD).mpr hpair
  apply peng_strict_width_all_large A u H hu hH hmax hcard
  intro x hx y hy hlt
  exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)
#print axioms peng_crt_strict_width_all_large
end Erdos287
