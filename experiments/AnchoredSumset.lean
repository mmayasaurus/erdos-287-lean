module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace Erdos287
open Finset
/-- Exact anchored coverage follows whenever two independent residue
sets have total cardinality exceeding that of the ambient group. -/
theorem anchored_sumset_witness {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (t : G) (h : Fintype.card G<A.card+B.card) :
    ∃ a∈A,∃ b∈B,a+b=t := by
  classical
  let C := B.image (fun b=>t-b)
  have hc : C.card=B.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    exact sub_right_injective he
  have hd : ¬Disjoint A C := by
    intro hh
    have hle : (A∪C).card≤Fintype.card G := card_le_univ _
    rw [card_union_of_disjoint hh,hc] at hle
    omega
  obtain ⟨a,ha,hac⟩ := not_disjoint_iff.mp hd
  obtain ⟨b,hb,he⟩ := mem_image.mp hac
  refine ⟨a,ha,b,hb,?_⟩
  rw [←he]
  exact sub_add_cancel _ _
#print axioms anchored_sumset_witness
end Erdos287
