import EqualGapPairPacking
import SparseReserveFineSupply
import SecondOrderPairDifferences
open scoped BigOperators
namespace Erdos287
/-- From a dense safe reserve, produce a positive proportion of
disjoint four-denominator configurations consisting of two
equal-gap pairs. Starts have bounded positive separation.
All four sites are even if the original reserve is even. -/
theorem second_order_pair_supply_distinct (S:Finset ℕ) (M D r R:ℕ)
    (hD:0<D) (hr:0<r) (hR:0<R)
    (hM:16*D*r≤M) (hM2:16*(16*D*r)*(16*D)*R≤M)
    (hS:∀ d∈S,d≤M) (hdense:D*S.card≥M):
    ∃ d:ℕ,0<d∧d<16*D*r∧
    ∃ G:Finset (ℕ×ℕ),
      (∀ q∈G,q.1∈S∧q.1+d∈S∧q.2∈S∧q.2+d∈S∧q.1+R≤q.2∧q.2-q.1<16*(16*D*r)*(16*D)*R)∧
      (∀ q∈G,q.1+d≠q.2∧q.1≠q.2+d)∧
      (↑G:Set (ℕ×ℕ)).PairwiseDisjoint (fun q=>({q.1,q.1+d,q.2,q.2+d}:Finset ℕ))∧
      G.card=M/(8*((16*D*r)*(16*D))) := by
  let K:=16*D*r
  have hK:0<K:=by dsimp [K];positivity
  obtain ⟨E,hE,hdis,hcard,hcoarse⟩:=sparse_reserve_fine_supply S M D r hD hr hM hS hdense
  have hEpos:0<E.card:=by rw [hcard];exact Nat.div_pos (by nlinarith [show 1≤r by omega]) (by positivity)
  obtain ⟨d,hd,hdK,T,hTcard,hT⟩:=equal_gap_pair_class E K hK
    (fun q hq=>⟨by have :=(hE q hq).2.2.1;omega,(hE q hq).2.2.2⟩) (hdis) (Finset.card_pos.mp hEpos)
  have hTdense:K*(16*D)*T.card≥M:=by
    have h1:M≤16*D*(M/(8*D)):=by
      have hd:=Nat.div_add_mod M (8*D)
      have hm:=Nat.mod_lt M (show 0<8*D by positivity)
      have he:16*D*(M/(8*D))=2*((8*D)*(M/(8*D))):=by ring
      rw [he]
      have hm':16*D≤M:=by nlinarith [show 1≤r by omega]
      omega
    rw [←hcard] at h1
    have h2:=Nat.mul_le_mul_left (16*D) hTcard
    nlinarith only [h1,h2]
  have hTM:∀ x∈T,x≤M:=fun x hx=>hS x (hE _ (hT x hx)).1
  let D2:=K*(16*D)
  have hD2:0<D2:=by dsimp [D2];positivity
  obtain ⟨G,hG,hGdis,hGc,_⟩:=sparse_reserve_fine_supply T M D2 R hD2 hR (by simpa [D2,K,mul_assoc] using hM2) hTM hTdense
  refine ⟨d,hd,hdK,G,?_,?_,?_,hGc⟩
  · intro q hq
    obtain ⟨h1,h2,h3,h4⟩:=hG q hq
    obtain ⟨ha,hb,_,_⟩:=hE _ (hT q.1 h1)
    obtain ⟨hc,he,_,_⟩:=hE _ (hT q.2 h2)
    exact ⟨ha,hb,hc,he,h3,by simpa [D2,K,mul_assoc] using h4⟩
  · intro q hq
    obtain ⟨h1,h2,h3,h4⟩:=hG q hq
    have hne:(q.1,q.1+d)≠(q.2,q.2+d):=fun h=>by have hh:=congrArg Prod.fst h;omega
    have hdj:=Finset.disjoint_left.mp (hdis (hT q.1 h1) (hT q.2 h2) hne)
    constructor
    · intro he
      exact hdj (a:=q.2) (by simp [←he]) (by simp)
    · intro he
      exact hdj (a:=q.1) (by simp) (by simp [←he])
  · intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro q hxq hyq
    have hxset:∃ a∈({x.1,x.2}:Finset ℕ),q∈({a,a+d}:Finset ℕ):=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hxq ⊢
      rcases hxq with h|h|h|h
      · exact ⟨x.1,Or.inl rfl,Or.inl h⟩
      · exact ⟨x.1,Or.inl rfl,Or.inr h⟩
      · exact ⟨x.2,Or.inr rfl,Or.inl h⟩
      · exact ⟨x.2,Or.inr rfl,Or.inr h⟩
    have hyset:∃ a∈({y.1,y.2}:Finset ℕ),q∈({a,a+d}:Finset ℕ):=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hyq ⊢
      rcases hyq with h|h|h|h
      · exact ⟨y.1,Or.inl rfl,Or.inl h⟩
      · exact ⟨y.1,Or.inl rfl,Or.inr h⟩
      · exact ⟨y.2,Or.inr rfl,Or.inl h⟩
      · exact ⟨y.2,Or.inr rfl,Or.inr h⟩
    obtain ⟨u,hu,huq⟩:=hxset
    obtain ⟨v,hv,hvq⟩:=hyset
    have hneuv:u≠v:=fun h=>(Finset.disjoint_left.mp (hGdis hx hy hne)) hu (h ▸ hv)
    have huT:u∈T:=by
      rcases Finset.mem_insert.mp hu with h|h
      · rw [h];exact (hG x hx).1
      · simp only [Finset.mem_singleton] at h
        rw [h];exact (hG x hx).2.1
    have hvT:v∈T:=by
      rcases Finset.mem_insert.mp hv with h|h
      · rw [h];exact (hG y hy).1
      · simp only [Finset.mem_singleton] at h
        rw [h];exact (hG y hy).2.1
    have hh:(u,u+d)≠(v,v+d):=fun h=>hneuv (congrArg Prod.fst h)
    exact (Finset.disjoint_left.mp (hdis (hT u huT) (hT v hvT) hh)) huq hvq
#print axioms second_order_pair_supply_distinct
end Erdos287
