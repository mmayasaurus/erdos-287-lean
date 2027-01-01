import PengSparseTranslatedColor
import PengFiniteEdgeGeneric
namespace Erdos287
/-- Sparse contact graph obstruction with the actual simultaneous
period. Independence capacity replaces the complete clique
condition, so this applies to graph-designed variants. -/
theorem peng_sparse_edge_period_bound (A:Finset ℕ) (E:ℕ→ℕ→Prop) [DecidableRel E]
    (H r:ℕ) (hmax:∀ a∈A,a≤H)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (hpair:∀ i∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      ∀ j∈(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2),
      i.1≡j.1 [MOD Nat.gcd (i.2-i.1) (j.2-j.1)]):
    A.card≤r*(Nat.log 2 (((A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2)).lcm (fun e=>e.2-e.1)+H)+1) := by
  let G:=(A×ˢA).filter (fun e=>e.1<e.2∧E e.1 e.2)
  let a:=fun e:ℕ×ℕ=>e.1
  let d:=fun e:ℕ×ℕ=>e.2-e.1
  have hD:∀ i∈G,0<d i:=by
    intro i hi
    exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2.1
  obtain ⟨u,hu,hU,hdU⟩:=(peng_finite_edge_translation_generic G a d hD).mpr hpair
  have hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a:=by
    intro x hx y hy hlt he
    exact hdU (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt,he⟩)
  have h:=peng_sparse_translated_color_bound A E u H r hu hmax hdiv hsym hcap
  have hlog:Nat.log 2 (u+H)≤Nat.log 2 (G.lcm d+H):=Nat.log_mono_right (Nat.add_le_add_right hU H)
  change A.card≤r*(Nat.log 2 (G.lcm d+H)+1)
  exact h.trans (Nat.mul_le_mul_left r (by omega))
#print axioms peng_sparse_edge_period_bound
end Erdos287
