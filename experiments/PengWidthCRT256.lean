import PengWidthScale256
import PengFiniteEdgeGeneric
namespace Erdos287
theorem peng_crt_scaled256 (A:Finset ℕ) (H:ℕ)
    (hmax:∀ a∈A,a≤H) (hcard:9≤A.card)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    256*2^(A.card-9)≤H := by
  let E:=(A×ˢA).filter (fun e=>e.1<e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈E,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic E a d hD).mpr hpair
  apply peng_width_scaled256 A u H hu hmax hcard
  intro x hx y hy hlt
  exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)
#print axioms peng_crt_scaled256
end Erdos287
