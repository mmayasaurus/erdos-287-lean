import PengWidthCliqueCRT
namespace Erdos287
/-- A general sparse design with pairwise-compatible edge
differences and independence capacity r requires enough width
to support its vertex count, irrespective of CRT witness size. -/
theorem peng_crt_sparse_width (A:Finset ℕ) (E:ℕ→ℕ→Prop) [DecidableRel E]
    (H r:ℕ) (hmax:∀ a∈A,a≤H)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    A.card≤r*(Nat.log 2 H+1)+1 := by
  let G:=(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈G,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2.1
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic G a d hD).mpr hpair
  apply peng_width_color_log A E u H r hu hmax _ hsym hcap
  intro x hx y hy hlt he
  exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt,he⟩)
#print axioms peng_crt_sparse_width
end Erdos287
