import CompactDemandSmallToggleCorollary
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Inverse cofactors larger than E cannot collide after subtracting
bounded rational grid offsets with denominator E, provided no wrap is possible. -/
theorem inverse_grid_shift_rigidity (p K E i j a b:ℕ) [Fact p.Prime]
    (hE:0 < E) (hi:E < i) (hj:E < j)
    (hib:i≤K) (hjb:j≤K) (ha:a≤2*E) (hb:b≤2*E)
    (hp:3*E*K^2 < p)
    (h:(i:ZMod p)⁻¹-(a:ZMod p)*(E:ZMod p)⁻¹=
      (j:ZMod p)⁻¹-(b:ZMod p)*(E:ZMod p)⁻¹):
    i=j ∧ a=b := by
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K, Nat.mul_le_mul_right (K^2) (show 1≤3*E by omega)]
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro hh
    have hd:p∣x:=(ZMod.natCast_eq_zero_iff x p).mp hh
    have :=Nat.le_of_dvd hx hd
    omega
  have hcast:((E*j+b*i*j:ℕ):ZMod p)=((E*i+a*i*j:ℕ):ZMod p):=by
    push_cast
    field_simp [unit i (by omega) hib,unit j (by omega) hjb,unit E hE (by omega)] at h
    linear_combination h
  have H1:E*j+b*i*j≤3*E*K^2:=by
    calc
      _≤E*K+(2*E)*K*K:=Nat.add_le_add (Nat.mul_le_mul_left E hjb) (Nat.mul_le_mul (Nat.mul_le_mul hb hib) hjb)
      _≤_:=by nlinarith [Nat.mul_le_mul_left E (Nat.le_mul_self K)]
  have H2:E*i+a*i*j≤3*E*K^2:=by
    calc
      _≤E*K+(2*E)*K*K:=Nat.add_le_add (Nat.mul_le_mul_left E hib) (Nat.mul_le_mul (Nat.mul_le_mul ha hib) hjb)
      _≤_:=by nlinarith [Nat.mul_le_mul_left E (Nat.le_mul_self K)]
  have eq:=congrArg ZMod.val hcast
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (H1.trans_lt hp),Nat.mod_eq_of_lt (H2.trans_lt hp)] at eq
  have hab:a=b:=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have h:=Nat.mul_le_mul_right (i*j) (show a+1≤b by omega)
      have ht:=Nat.mul_lt_mul_of_pos_right hj (show 0 < i by omega)
      nlinarith [Nat.zero_le (E*j)]
    · have h:=Nat.mul_le_mul_right (i*j) (show b+1≤a by omega)
      have ht:=Nat.mul_lt_mul_of_pos_right hi (show 0 < j by omega)
      nlinarith [Nat.zero_le (E*i)]
  subst b
  have eq':E*j=E*i:=by omega
  exact ⟨(Nat.eq_of_mul_eq_mul_left hE eq').symm,rfl⟩

theorem inverse_grid_anchor_card (p K E:ℕ) [Fact p.Prime] (D:Finset ℕ) (a:ℕ→ℕ)
    (hE:0 < E) (hD:∀ d∈D,E < d ∧ d≤K) (ha:∀ d∈D,a d≤2*E)
    (hp:3*E*K^2 < p):
    (D.image (fun d:ℕ=>(d:ZMod p)⁻¹-(a d:ZMod p)*(E:ZMod p)⁻¹)).card=D.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  exact (inverse_grid_shift_rigidity p K E i j (a i) (a j) hE
    (hD i hi).1 (hD j hj).1 (hD i hi).2 (hD j hj).2 (ha i hi) (ha j hj) hp he).1

theorem inverse_grid_toggle_anchor_rank (p K E:ℕ) [Fact p.Prime]
    (D F:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ) (a:ℕ→ℕ)
    (hE:0 < E) (hD:∀ d∈D,E < d ∧ d≤K) (ha:∀ d∈D,a d≤2*E)
    (hp:3*E*K^2 < p)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hT:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p))
    (hgrid:∀ d∈D,((∑ x∈T d∩F,w x:ℕ):ZMod p)=(a d:ZMod p)*(E:ZMod p)⁻¹):
    (witnessAnchors p D F w T).card=D.card := by
  classical
  have hfun:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d\F,w x):ℕ):ZMod p)=
      (d:ZMod p)⁻¹-(a d:ZMod p)*(E:ZMod p)⁻¹ := by
    intro d hd
    have hs:(∑ x∈T d\F,w x)+(∑ x∈T d∩F,w x)=∑ x∈T d,w x:=by
      rw [←Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy=>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2))]
      congr 1
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have ht:=hT d hd
    rw [←hs] at ht
    push_cast at ht ⊢
    have hg:=hgrid d hd
    rw [hw d hd] at ht
    push_cast at hg
    linear_combination ht - hg
  unfold witnessAnchors
  rw [Finset.image_congr hfun]
  exact inverse_grid_anchor_card p K E D a hE hD ha hp

#print axioms inverse_grid_toggle_anchor_rank
#print axioms inverse_grid_shift_rigidity
#print axioms inverse_grid_anchor_card
end Erdos287
