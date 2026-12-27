import ProperPowerRelativeBudget
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A certified loss budget can be subtracted from any eligible subset,
not only from a pool with independent choices. -/
theorem retained_subpool_budget (T E P Q:Finset ℕ) (B₁ B₂ R:ℕ)
    (hE:E⊆T) (hP:P.card≤B₁) (hQ:Q.card≤B₂)
    (hsize:R+B₁+B₂≤E.card) :
    R≤(E \ (P∪Q)).card := by
  classical
  have hU:(P∪Q).card≤B₁+B₂:=(Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ)
  have hsub:E∩(P∪Q)⊆P∪Q:=Finset.inter_subset_right
  have hI: (E∩(P∪Q)).card≤B₁+B₂:=(Finset.card_le_card hsub).trans hU
  have hcard:=Finset.card_sdiff_add_card_inter E (P∪Q)
  omega

/-- Combine a relative proper-power bound with an ordinary-prime budget
on the same pool, preserving any previously checked eligibility subset.
G is a guaranteed number of good choices. -/
theorem unified_relative_loss (T E P Q:Finset ℕ) (A M B C D G O:ℕ)
    (hA:0<A) (hC:0<C) (hD:0<D)
    (hscale:M≤C*A*T.card)
    (hT:2*D*B≤T.card) (hM:2*C*D*B≤M.sqrt)
    (hE:E⊆T)
    (hP:P.card≤B*(M.sqrt/A+1)) (hQ:Q.card≤O)
    (hsize:G+T.card/D+O≤E.card) :
    G≤(E \ (P∪Q)).card := by
  have hp:=power_contact_relative_budget M A T.card B C D hA hC hscale hT hM
  have hp':D*P.card≤T.card:=(Nat.mul_le_mul_left _ hP).trans hp
  have hp'' : P.card≤T.card/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hp')
  exact retained_subpool_budget T E P Q (T.card/D) O G hE hp'' hQ hsize

#print axioms retained_subpool_budget
#print axioms unified_relative_loss
end Erdos287

namespace Erdos287
/-- A fixed positive-density eligible set survives both proper powers
and ordinary-prime losses whenever their combined fractions are small.
Using integer inequalities avoids any rounding assumption. -/
theorem eligible_density_survives (T E P Q:Finset ℕ) (a b d:ℕ)
    (ha:0<a) (hb:0<b) (hd:0<d)
    (hE:E⊆T)
    (hden:b*T.card≤a*E.card)
    (hP:d*P.card≤T.card) (hQ:d*Q.card≤T.card)
    (hmargin:4*a≤b*d) :
    b*T.card≤2*a*(E \ (P∪Q)).card := by
  have hc := Finset.card_sdiff_add_card_inter E (P∪Q)
  have hsub : E∩(P∪Q)⊆P∪Q:=Finset.inter_subset_right
  have hI := (Finset.card_le_card hsub).trans (Finset.card_union_le P Q)
  have hI' : d*(E∩(P∪Q)).card≤2*T.card := by
    have hh:=Nat.mul_le_mul_left d hI
    nlinarith
  have hIloss : (2*a)*(E∩(P∪Q)).card≤b*T.card := by
    have h1:=Nat.mul_le_mul_right (E∩(P∪Q)).card hmargin
    have h2:=Nat.mul_le_mul_left b hI'
    have h3:d*((4*a)*(E∩(P∪Q)).card)≤d*(2*b*T.card) := by
      nlinarith
    have h4 := Nat.le_of_mul_le_mul_left h3 hd
    nlinarith
  have hEq : 2*a*E.card=2*a*(E \ (P∪Q)).card+2*a*(E∩(P∪Q)).card := by
    rw [←hc,mul_add]
  nlinarith
#print axioms eligible_density_survives
end Erdos287

namespace Erdos287
/-- If every considered multiplier has a fixed number of potentially
useful small-prime choices, a small total contact incidence budget
leaves at least one multiplier with many unblocked choices. -/
theorem average_contact_surviving_row (T L:Finset ℕ) (bad:ℕ→ℕ→Prop)
    [DecidableRel bad] (R B:ℕ)
    (hT:T.Nonempty) (hTotal:∑ t∈T,(L.filter (bad t)).card≤B)
    (hMargin:B < T.card*(L.card-R+1)) (hR:R≤L.card) :
    ∃ t∈T,R≤(L.filter (fun l=>¬bad t l)).card := by
  by_contra! hn
  have hlocal : ∀ t∈T,L.card-R+1≤(L.filter (bad t)).card := by
    intro t ht
    have h:=Finset.card_filter_add_card_filter_not (s:=L) (p:=bad t)
    have hh:=hn t ht
    omega
  have hs:=Finset.sum_le_sum hlocal
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  exact (not_lt_of_ge (hs.trans hTotal)) hMargin

#print axioms average_contact_surviving_row
end Erdos287

namespace Erdos287
/-- Columnwise contact estimates combine with an arbitrary eligible
multiplier subset. One eligible multiplier has sufficiently many
surviving small-prime choices if the total column loss is small. -/
theorem column_contact_budget_survivor (E L:Finset ℕ)
    (bad:ℕ→ℕ→Prop) [DecidableRel bad] (R B:ℕ)
    (hE:E.Nonempty) (hR:R≤L.card)
    (hcol:∀ l∈L,(E.filter (fun t=>bad t l)).card≤B)
    (hmargin:L.card*B<E.card*(L.card-R+1)) :
    ∃ t∈E,R≤(L.filter (fun l=>¬bad t l)).card := by
  classical
  have hsum:∑ t∈E,(L.filter (bad t)).card = ∑ l∈L,(E.filter (fun t=>bad t l)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hcolsum := Finset.sum_le_sum hcol
  simp only [Finset.sum_const,nsmul_eq_mul] at hcolsum
  exact average_contact_surviving_row E L bad R (L.card*B) hE
    (hsum.le.trans hcolsum) hmargin hR

#print axioms column_contact_budget_survivor
end Erdos287

namespace Erdos287
/-- No independence between ordinary and proper-power events is
needed for the averaging reduction. Columnwise budgets suffice. -/
theorem joint_prime_contact_survivor (E L:Finset ℕ)
    (P Q:ℕ→ℕ→Prop) [DecidableRel P] [DecidableRel Q]
    (R BP BQ:ℕ) (hE:E.Nonempty) (hR:R≤L.card)
    (hP:∀ l∈L,(E.filter (fun t=>P t l)).card≤BP)
    (hQ:∀ l∈L,(E.filter (fun t=>Q t l)).card≤BQ)
    (hmargin:L.card*(BP+BQ)<E.card*(L.card-R+1)) :
    ∃ t∈E,R≤(L.filter (fun l=>¬(P t l∨Q t l))).card := by
  apply column_contact_budget_survivor E L (fun t l=>P t l∨Q t l) R (BP+BQ) hE hR _ hmargin
  intro l hl
  have he:E.filter (fun t=>P t l∨Q t l)=(E.filter (fun t=>P t l))∪(E.filter (fun t=>Q t l)):=by
    ext t
    simp only [Finset.mem_filter,Finset.mem_union]
    tauto
  rw [he]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hP l hl) (hQ l hl))

#print axioms joint_prime_contact_survivor
end Erdos287

namespace Erdos287
/-- The column estimate may be made on the entire pool, while the
averaging chooses only from the smaller eligible subset. -/
theorem joint_contact_from_full_pool (T E L:Finset ℕ)
    (P Q:ℕ→ℕ→Prop) [DecidableRel P] [DecidableRel Q]
    (a b d R:ℕ) (hE:E⊆T) (hEn:E.Nonempty)
    (ha:0<a) (hb:0<b) (hd:0<d) (hR:R≤L.card)
    (hden:b*T.card≤a*E.card)
    (hP:∀ l∈L,d*(T.filter (fun t=>P t l)).card≤T.card)
    (hQ:∀ l∈L,d*(T.filter (fun t=>Q t l)).card≤T.card)
    (hmargin:2*a*L.card < b*d*(L.card-R+1))
    (hT:T.Nonempty) :
    ∃ t∈E,R≤(L.filter (fun l=>¬(P t l∨Q t l))).card := by
  let B:=T.card/d
  have hbP:∀ l∈L,(E.filter (fun t=>P t l)).card≤B:=by
    intro l hl
    have hsub:E.filter (fun t=>P t l)⊆T.filter (fun t=>P t l):=Finset.filter_subset_filter _ hE
    apply (Finset.card_le_card hsub).trans
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hP l hl)
  have hbQ:∀ l∈L,(E.filter (fun t=>Q t l)).card≤B:=by
    intro l hl
    have hsub:E.filter (fun t=>Q t l)⊆T.filter (fun t=>Q t l):=Finset.filter_subset_filter _ hE
    apply (Finset.card_le_card hsub).trans
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hQ l hl)
  have hpT:0<T.card:=Finset.card_pos.mpr hT
  have hB:B*d≤T.card:=Nat.div_mul_le_self _ _
  have h1:2*a*L.card*T.card < b*d*(L.card-R+1)*T.card :=
    Nat.mul_lt_mul_of_pos_right hmargin hpT
  have h2:(2*a*L.card)*(B*d)≤(2*a*L.card)*T.card:=Nat.mul_le_mul_left _ hB
  have h3:(b*T.card)*(d*(L.card-R+1))≤(a*E.card)*(d*(L.card-R+1)):=Nat.mul_le_mul_right _ hden
  have h4:(a*d)*(L.card*(B+B))<(a*d)*(E.card*(L.card-R+1)):=by
    nlinarith only [h1,h2,h3]
  have h5:=Nat.lt_of_mul_lt_mul_left h4
  exact joint_prime_contact_survivor E L P Q R B B hEn hR hbP hbQ h5

#print axioms joint_contact_from_full_pool
end Erdos287

namespace Erdos287
/-- The ordinary-prime budget may be much larger than the proper-power
budget. Keeping the two denominators separate avoids throwing away
the vanishing bound when ordinary contacts have only a fixed saving. -/
theorem joint_contact_unequal_losses (T E L:Finset ℕ)
    (P Q:ℕ→ℕ→Prop) [DecidableRel P] [DecidableRel Q]
    (a b d e R:ℕ) (hE:E⊆T) (hEn:E.Nonempty)
    (hd:0<d) (he:0<e) (hR:R≤L.card)
    (hden:b*T.card≤a*E.card)
    (hP:∀ l∈L,d*(T.filter (fun t=>P t l)).card≤T.card)
    (hQ:∀ l∈L,e*(T.filter (fun t=>Q t l)).card≤T.card)
    (hmargin:a*(d+e)*L.card < b*d*e*(L.card-R+1))
    (hT:T.Nonempty) :
    ∃ t∈E,R≤(L.filter (fun l=>¬(P t l∨Q t l))).card := by
  let BP:=T.card/d
  let BQ:=T.card/e
  have hbP:∀ l∈L,(E.filter (fun t=>P t l)).card≤BP:=by
    intro l hl
    have hsub:E.filter (fun t=>P t l)⊆T.filter (fun t=>P t l):=Finset.filter_subset_filter _ hE
    exact (Finset.card_le_card hsub).trans ((Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hP l hl))
  have hbQ:∀ l∈L,(E.filter (fun t=>Q t l)).card≤BQ:=by
    intro l hl
    have hsub:E.filter (fun t=>Q t l)⊆T.filter (fun t=>Q t l):=Finset.filter_subset_filter _ hE
    exact (Finset.card_le_card hsub).trans ((Nat.le_div_iff_mul_le he).mpr (by simpa [mul_comm] using hQ l hl))
  have hpT:0<T.card:=Finset.card_pos.mpr hT
  have hBP:BP*d≤T.card:=Nat.div_mul_le_self _ _
  have hBQ:BQ*e≤T.card:=Nat.div_mul_le_self _ _
  have h1:=Nat.mul_lt_mul_of_pos_right hmargin hpT
  have h2:=Nat.mul_le_mul_left (a*L.card*e) hBP
  have h3:=Nat.mul_le_mul_left (a*L.card*d) hBQ
  have h4:=Nat.mul_le_mul_right (d*e*(L.card-R+1)) hden
  have h5:(a*d*e)*(L.card*(BP+BQ))<(a*d*e)*(E.card*(L.card-R+1)):=by
    nlinarith only [h1,h2,h3,h4]
  exact joint_prime_contact_survivor E L P Q R BP BQ hEn hR hbP hbQ (Nat.lt_of_mul_lt_mul_left h5)

#print axioms joint_contact_unequal_losses
end Erdos287
