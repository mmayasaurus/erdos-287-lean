import PengMultiModWidth
namespace Erdos287
open scoped BigOperators
theorem peng_multi_mod_crt_width (A:Finset ℕ) (E:ℕ→ℕ→Prop) [DecidableRel E]
    (H r:ℕ) (Q:Finset ℕ) (hq:∀ q∈Q,0<q)
    (hmax:∀ a∈A,a≤H)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    A.card≤H/(Q.lcm id)+1+∑ q∈Q,(q-1)*r := by
  let G:=(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈G,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2.1
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic G a d hD).mpr hpair
  apply peng_multi_mod_width A E u H r Q hq hmax _ hsym hcap
  intro x hx y hy hlt he
  exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt,he⟩)
#print axioms peng_multi_mod_crt_width
end Erdos287
