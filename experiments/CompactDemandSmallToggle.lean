import CompactDemandAnchorSingleton
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_small_toggle_disjoint (p K e:ℕ) [Fact p.Prime]
    (A B:Finset ℕ) (he:0 < e) (heb:e≤K) (hp:2*K^2 < p)
    (hA:∀ i∈A,0 < i ∧ i≤K) (hB:∀ j∈B,e≤j ∧ j≤K):
    Disjoint (A.image (fun i:ℕ=>(i:ZMod p)⁻¹))
      (B.image (fun j:ℕ=>(j:ZMod p)⁻¹-(e:ZMod p)⁻¹)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro r hr hs
  obtain ⟨i,hi,hi'⟩:=Finset.mem_image.mp hr
  obtain ⟨j,hj,hj'⟩:=Finset.mem_image.mp hs
  have hj0:0 < j:=he.trans_le (hB j hj).1
  have eq:(j:ZMod p)⁻¹-(i:ZMod p)⁻¹=(e:ZMod p)⁻¹:=by
    rw [hi',←hj']
    ring
  have h:=inverse_difference_rigidity p K j i e hj0 (hA i hi).1 he (hB j hj).2 (hA i hi).2 heb hp eq
  have ht: j < e:=(reciprocal_difference_factor j i e hj0 (hA i hi).1 he h).1
  exact (not_lt_of_ge (hB j hj).1) ht

theorem inverse_small_toggle_rank (p K e:ℕ) [Fact p.Prime]
    (D:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ)
    (he:0 < e) (heb:e≤K) (hp:2*K^2 < p)
    (hD:∀ d∈D,e≤d ∧ d≤K)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hwe:(w e:ZMod p)=(e:ZMod p)⁻¹)
    (hT:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p)):
    (witnessAnchors p D {e} w T).card=D.card := by
  classical
  unfold witnessAnchors
  apply Finset.card_image_of_injOn
  let f:ℕ→ZMod p:=fun d=>(((∑ x∈D,w x)+(∑ x∈T d\{e},w x):ℕ):ZMod p)
  have hf (d:ℕ) (hd:d∈D): f d=if e∈T d then (d:ZMod p)⁻¹-(e:ZMod p)⁻¹ else (d:ZMod p)⁻¹:=by
    dsimp [f]
    split_ifs with h
    · have eq:T d\{e}=(T d).erase e:=by ext x; simp [and_comm]
      have ht:=hT d hd
      rw [←Finset.sum_erase_add _ _ h] at ht
      rw [eq]
      push_cast at ht ⊢
      rw [←hw d hd,←hwe]
      linear_combination ht
    · have eq:T d\{e}=T d:=by
        ext x
        simp only [Finset.mem_sdiff,Finset.mem_singleton]
        constructor
        · exact fun h=>h.1
        · intro hx
          exact ⟨hx,fun hh=>h (hh▸hx)⟩
      rw [eq,hT d hd,hw d hd]
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K]
  have hinj (i j:ℕ) (hi:i∈D) (hj:j∈D)
      (eq:(i:ZMod p)⁻¹=(j:ZMod p)⁻¹):i=j:=by
    have eq:=congrArg ZMod.val (inv_injective eq)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((hD i hi).2.trans_lt hKp),Nat.mod_eq_of_lt ((hD j hj).2.trans_lt hKp)] at eq
    exact eq
  have hdis:=inverse_small_toggle_disjoint p K e D D he heb hp
    (fun i hi=>⟨he.trans_le (hD i hi).1,(hD i hi).2⟩) hD
  intro i hi j hj eq
  change f i=f j at eq
  rw [hf i hi,hf j hj] at eq
  split_ifs at eq with h1 h2
  · exact hinj i j hi hj (sub_left_inj.mp eq)
  · exact False.elim (Finset.disjoint_left.mp hdis (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
      (Finset.mem_image.mpr ⟨i,hi,eq⟩))
  · exact False.elim (Finset.disjoint_left.mp hdis (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      (Finset.mem_image.mpr ⟨j,hj,eq.symm⟩))
  · exact hinj i j hi hj eq

#print axioms inverse_small_toggle_disjoint
#print axioms inverse_small_toggle_rank
end Erdos287
