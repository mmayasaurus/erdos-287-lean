import CompactDemandGridSupply
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Inverse cofactors larger than E cannot collide after subtracting
bounded rational grid offsets with denominator E, provided no wrap is possible. -/
theorem inverse_grid_shift_rigidity_wide (p K E i j a b:ℕ) [Fact p.Prime]
    (hE:0 < E) (hi:E < i) (hj:E < j)
    (hib:i≤K) (hjb:j≤K) (ha:a≤4*E) (hb:b≤4*E)
    (hp:5*E*K^2 < p)
    (h:(i:ZMod p)⁻¹-(a:ZMod p)*(E:ZMod p)⁻¹=
      (j:ZMod p)⁻¹-(b:ZMod p)*(E:ZMod p)⁻¹):
    i=j ∧ a=b := by
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K, Nat.mul_le_mul_right (K^2) (show 1≤5*E by omega)]
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro hh
    have hd:p∣x:=(ZMod.natCast_eq_zero_iff x p).mp hh
    have :=Nat.le_of_dvd hx hd
    omega
  have hcast:((E*j+b*i*j:ℕ):ZMod p)=((E*i+a*i*j:ℕ):ZMod p):=by
    push_cast
    field_simp [unit i (by omega) hib,unit j (by omega) hjb,unit E hE (by omega)] at h
    linear_combination h
  have H1:E*j+b*i*j≤5*E*K^2:=by
    calc
      _≤E*K+(4*E)*K*K:=Nat.add_le_add (Nat.mul_le_mul_left E hjb) (Nat.mul_le_mul (Nat.mul_le_mul hb hib) hjb)
      _≤_:=by nlinarith [Nat.mul_le_mul_left E (Nat.le_mul_self K)]
  have H2:E*i+a*i*j≤5*E*K^2:=by
    calc
      _≤E*K+(4*E)*K*K:=Nat.add_le_add (Nat.mul_le_mul_left E hib) (Nat.mul_le_mul (Nat.mul_le_mul ha hib) hjb)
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


theorem inverse_grid_product_rank (p K E:ℕ) [Fact p.Prime] (D H:Finset ℕ) (a:ℕ→ℕ)
    (hE:0 < E) (hD:∀ d∈D,E < d ∧ d≤K) (ha:∀ d∈D,a d≤2*E)
    (hH:∀ h∈H,h≤2*E) (hp:5*E*K^2 < p):
    ((D ×ˢ H).image (fun q:ℕ×ℕ=>(q.1:ZMod p)⁻¹+
      ((q.2:ZMod p)-(a q.1:ZMod p))*(E:ZMod p)⁻¹)).card=D.card*H.card := by
  classical
  rw [←Finset.card_product]
  apply Finset.card_image_of_injOn
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
  obtain ⟨hi,hx⟩:=Finset.mem_product.mp hi
  obtain ⟨hj,hy⟩:=Finset.mem_product.mp hj
  have h1:x≤2*E:=hH x hx
  have h2:y≤2*E:=hH y hy
  have h3:a i≤2*E:=ha i hi
  have h4:a j≤2*E:=ha j hj
  let b:=2*E+a i-x
  let c:=2*E+a j-y
  have hb:b≤4*E:=by dsimp [b];omega
  have hc:c≤4*E:=by dsimp [c];omega
  have heb:(b:ZMod p)=(2*E:ℕ)+(a i:ZMod p)-(x:ZMod p):=by
    dsimp [b]
    rw [Nat.cast_sub (by omega),Nat.cast_add]
  have hec:(c:ZMod p)=(2*E:ℕ)+(a j:ZMod p)-(y:ZMod p):=by
    dsimp [c]
    rw [Nat.cast_sub (by omega),Nat.cast_add]
  have h:(i:ZMod p)⁻¹-(b:ZMod p)*(E:ZMod p)⁻¹=
      (j:ZMod p)⁻¹-(c:ZMod p)*(E:ZMod p)⁻¹:=by
    rw [heb,hec]
    change (i:ZMod p)⁻¹+((x:ZMod p)-(a i:ZMod p))*(E:ZMod p)⁻¹=
      (j:ZMod p)⁻¹+((y:ZMod p)-(a j:ZMod p))*(E:ZMod p)⁻¹ at eq
    linear_combination eq
  obtain ⟨hij,hbc⟩:=inverse_grid_shift_rigidity_wide p K E i j b c hE
    (hD i hi).1 (hD j hj).1 (hD i hi).2 (hD j hj).2 hb hc hp h
  subst j
  have hxy:x=y:=by dsimp [b,c] at hbc;omega
  exact Prod.ext rfl hxy

#print axioms inverse_grid_shift_rigidity_wide
#print axioms inverse_grid_product_rank
end Erdos287
