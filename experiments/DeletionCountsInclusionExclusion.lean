module
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287
open Finset
/-- If two requested memberships occur often enough separately, a
joint witness exists with no Fourier estimate. -/
theorem two_request_card_lower {α : Type*} [DecidableEq α]
    (U A B : Finset α) (ha : A⊆U) (hb : B⊆U) :
    A.card+B.card≤U.card+(A∩B).card := by
  have h:=card_union_add_card_inter A B
  have hle:=card_le_card (union_subset ha hb)
  omega
theorem two_request_card_witness {α : Type*} [DecidableEq α]
    (U A B : Finset α) (ha : A⊆U) (hb : B⊆U)
    (h : U.card<A.card+B.card) : ∃ x∈A,x∈B := by
  have hh:=two_request_card_lower U A B ha hb
  have hp : 0<(A∩B).card := by omega
  obtain ⟨x,hx⟩:=card_pos.mp hp
  exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
#print axioms two_request_card_witness
end Erdos287
