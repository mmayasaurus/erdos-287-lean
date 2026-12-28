import PrimeDyadicPartnerContact
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- Four independently estimated contact-loss sets are enough:
two for the active column and two for its proposed dyadic partner.
No independence assumption on losses is needed. -/
theorem common_partner_contact_budget (E J:Finset ℕ) (P O P' O':ℕ→Finset ℕ)
    (hE:E.Nonempty)
    (hP:∀ q∈J,8*(P q).card≤E.card)
    (hO:∀ q∈J,8*(O q).card≤E.card)
    (hP':∀ q∈J,8*(P' q).card≤E.card)
    (hO':∀ q∈J,8*(O' q).card≤E.card):
    ∃ s∈E, J.card≤2*(J.filter (fun q=>s∉P q∪O q∪P' q∪O' q)).card := by
  classical
  let B:=fun q=>P q∪O q∪P' q∪O' q
  have hB:∀ q∈J,2*(B q).card≤E.card:=by
    intro q hq
    have h1:=Finset.card_union_le (P q) (O q)
    have h2:=Finset.card_union_le (P q∪O q) (P' q)
    have h3:=Finset.card_union_le (P q∪O q∪P' q) (O' q)
    dsimp [B]
    have h4:=hP q hq;have h5:=hO q hq;have h6:=hP' q hq;have h7:=hO' q hq
    omega
  have hG:∀ q∈J,E.card≤2*(E.filter (fun s=>s∉B q)).card:=by
    intro q hq
    have hI:(E∩B q).card≤(B q).card:=Finset.card_le_card Finset.inter_subset_right
    have hsplit:=Finset.card_sdiff_add_card_inter E (B q)
    have he:E.filter (fun s=>s∉B q)=E\B q:=by ext x;simp
    rw [he]
    have hh:=hB q hq
    omega
  have hsum:∑ s∈E,(J.filter (fun q=>s∉B q)).card=∑ q∈J,(E.filter (fun s=>s∉B q)).card:=by
    calc
      _=∑ s∈E,∑ q∈J,if s∉B q then (1:ℕ) else 0:=by
        apply Finset.sum_congr rfl
        intro s hs
        rw [←Finset.sum_filter];simp
      _=∑ q∈J,∑ s∈E,if s∉B q then (1:ℕ) else 0:=Finset.sum_comm
      _=_:=by apply Finset.sum_congr rfl;intro q hq;rw [←Finset.sum_filter];simp
  by_contra! hn
  have hlt:∑ s∈E,2*(J.filter (fun q=>s∉B q)).card<∑ _s∈E,J.card:=by
    apply Finset.sum_lt_sum_of_nonempty hE
    intro s hs
    exact hn s hs
  rw [←Finset.mul_sum,hsum] at hlt
  have hge:∑ _q∈J,E.card≤∑ q∈J,2*(E.filter (fun s=>s∉B q)).card:=Finset.sum_le_sum hG
  rw [←Finset.mul_sum] at hge
  simp only [Finset.sum_const,nsmul_eq_mul] at hlt hge
  simp only [Nat.cast_id] at hlt hge
  have he:E.card*J.card=J.card*E.card:=Nat.mul_comm _ _
  omega
#print axioms common_partner_contact_budget
end Erdos287
