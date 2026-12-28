import RoughFamilyFourierMenu
open scoped BigOperators
namespace Erdos287
/-- For fixed positive slopes, excluding previously used denominator sites
costs at most one multiplier per forbidden site per slope. -/
theorem multiplier_forbidden_card (E S : Finset ℕ) (a:ℕ) (ha:0<a) :
    (E.filter (fun s=>a*s∈S)).card≤S.card := by
  classical
  let T:=E.filter (fun s=>a*s∈S)
  have hinj:Function.Injective (fun s:ℕ=>a*s) :=
    fun x y h=>Nat.eq_of_mul_eq_mul_left ha h
  have hsub:T.image (fun s=>a*s)⊆S:=by
    intro x hx
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hs).2
  rw [←Finset.card_image_of_injective T hinj]
  exact Finset.card_le_card hsub

/-- A global forbidden set can be accommodated at the averaging stage,
provided it is small compared with the eligible multiplier pool. -/
theorem rough_family_avoid_prior_sites
    (E J S:Finset ℕ) (X D:ℕ) (A B:ℕ→Finset ℕ) (u v:ℕ→ℕ)
    (hE:E.Nonempty) (hD:0<D) (hden:8*X≤D*E.card)
    (hS:8*S.card≤E.card)
    (hA:∀ q∈J,D*(A q).card≤X)
    (hB:∀ q∈J,D*(B q).card≤X)
    (hu:∀ q∈J,0<u q) (hv:∀ q∈J,0<v q):
    ∃ s∈E,J.card≤2*(J.filter (fun q=>s∉A q∪B q∧
      u q*s∉S∧v q*s∉S)).card := by
  classical
  let U:=fun q=>A q∪B q
  let P:=fun q=>E.filter (fun s=>u q*s∈S)
  let Q:=fun q=>E.filter (fun s=>v q*s∈S)
  let R:=fun q=>U q∪(P q∪Q q)
  have hR:∀ q∈J,2*(R q).card≤E.card:=by
    intro q hq
    have h1:=Finset.card_union_le (A q) (B q)
    have h2:=Nat.mul_le_mul_left D h1
    have h3:=hA q hq
    have h4:=hB q hq
    have h5:D*(4*(U q).card)≤D*E.card:=by dsimp [U];nlinarith only [h2,h3,h4,hden]
    have h6:=Nat.le_of_mul_le_mul_left h5 hD
    have hp:=multiplier_forbidden_card E S (u q) (hu q hq)
    have hq':=multiplier_forbidden_card E S (v q) (hv q hq)
    have h7:=Finset.card_union_le (P q) (Q q)
    have h8:=Finset.card_union_le (U q) (P q∪Q q)
    change (P q).card≤S.card at hp
    change (Q q).card≤S.card at hq'
    change 2*(U q∪(P q∪Q q)).card≤E.card
    omega
  have hG:∀ q∈J,E.card≤2*(E.filter (fun s=>s∉R q)).card:=by
    intro q hq
    have hi:(E∩R q).card≤(R q).card:=Finset.card_le_card Finset.inter_subset_right
    have hs:=Finset.card_sdiff_add_card_inter E (R q)
    have he:E.filter (fun s=>s∉R q)=E\R q:=by ext x;simp
    rw [he]
    have hh:=hR q hq
    omega
  have hsum:∑ s∈E,(J.filter (fun q=>s∉R q)).card=∑ q∈J,(E.filter (fun s=>s∉R q)).card:=by
    calc
      _=∑ s∈E,∑ q∈J,if s∉R q then (1:ℕ) else 0:=by
        apply Finset.sum_congr rfl
        intro s hs
        rw [←Finset.sum_filter];simp
      _=∑ q∈J,∑ s∈E,if s∉R q then (1:ℕ) else 0:=Finset.sum_comm
      _=_:=by apply Finset.sum_congr rfl;intro q hq;rw [←Finset.sum_filter];simp
  have hex:∃ s∈E,J.card≤2*(J.filter (fun q=>s∉R q)).card:=by
    by_contra! hn
    have hlt:∑ s∈E,2*(J.filter (fun q=>s∉R q)).card<∑ _s∈E,J.card:=by
      apply Finset.sum_lt_sum_of_nonempty hE
      intro s hs
      exact hn s hs
    rw [←Finset.mul_sum,hsum] at hlt
    have hge:∑ _q∈J,E.card≤∑ q∈J,2*(E.filter (fun s=>s∉R q)).card:=Finset.sum_le_sum hG
    rw [←Finset.mul_sum] at hge
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hlt hge
    have he:E.card*J.card=J.card*E.card:=Nat.mul_comm _ _
    omega
  obtain ⟨s,hs,hg⟩:=hex
  refine ⟨s,hs,?_⟩
  have he:J.filter (fun q=>s∉R q)=J.filter (fun q=>s∉A q∪B q∧u q*s∉S∧v q*s∉S):=by
    ext q
    simp [R,U,P,Q,hs,not_or, and_assoc]
  rwa [←he]
#print axioms multiplier_forbidden_card
#print axioms rough_family_avoid_prior_sites
end Erdos287
