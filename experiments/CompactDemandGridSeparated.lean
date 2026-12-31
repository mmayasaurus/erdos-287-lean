import CompactDemandGridFiltered
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem inverse_grid_separated_product (p K E M:ℕ) [Fact p.Prime]
    (D H:Finset ℕ) (a:ℕ→ℕ)
    (hE:0 < E) (hEK:E≤K) (hp:K < p) (hpM:2*M < p)
    (hD:∀ d∈D,0 < d ∧ d≤K) (ha:∀ d∈D,a d≤M)
    (hH:∀ h∈H,h≤M)
    (hsep:∀ i∈D,∀ j∈D,i≠j→∀ t:ℕ,0 < t→t≤2*M→
       (i:ZMod p)⁻¹-(j:ZMod p)⁻¹≠(t:ZMod p)*(E:ZMod p)⁻¹):
    ((D ×ˢ H).image (fun q:ℕ×ℕ=>(q.1:ZMod p)⁻¹+
      ((q.2:ZMod p)-(a q.1:ZMod p))*(E:ZMod p)⁻¹)).card=D.card*H.card := by
  classical
  rw [←Finset.card_product]
  apply Finset.card_image_of_injOn
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
  obtain ⟨hi,hx⟩:=Finset.mem_product.mp hi
  obtain ⟨hj,hy⟩:=Finset.mem_product.mp hj
  change i∈D at hi
  change j∈D at hj
  change x∈H at hx
  change y∈H at hy
  change (i:ZMod p)⁻¹+((x:ZMod p)-(a i:ZMod p))*(E:ZMod p)⁻¹=
    (j:ZMod p)⁻¹+((y:ZMod p)-(a j:ZMod p))*(E:ZMod p)⁻¹ at eq
  have hEp:E < p:=hEK.trans_lt hp
  have hEn:(E:ZMod p)≠0:=by
    intro he
    have :=Nat.le_of_dvd hE ((ZMod.natCast_eq_zero_iff E p).mp he)
    omega
  have hxi:x≤M:=hH x hx
  have hyj:y≤M:=hH y hy
  have hai:a i≤M:=ha i hi
  have haj:a j≤M:=ha j hj
  have hij:i=j:=by
    by_contra hn
    rcases lt_trichotomy (x+a j) (y+a i) with hlt|he|hgt
    · let t:=y+a i-(x+a j)
      have ht:0 < t:=by dsimp [t];omega
      have htb:t≤2*M:=by dsimp [t];omega
      have htcast:(t:ZMod p)=(y:ZMod p)+(a i:ZMod p)-((x:ZMod p)+(a j:ZMod p)):=by
        dsimp [t];rw [Nat.cast_sub hlt.le,Nat.cast_add,Nat.cast_add]
      apply hsep i hi j hj hn t ht htb
      rw [htcast]
      linear_combination eq
    · have hcast: (x:ZMod p)+(a j:ZMod p)=(y:ZMod p)+(a i:ZMod p):=by simpa only [Nat.cast_add] using congrArg (fun n:ℕ=>(n:ZMod p)) he
      have hInv:(i:ZMod p)⁻¹=(j:ZMod p)⁻¹:=by linear_combination eq - hcast*(E:ZMod p)⁻¹
      have hval:=congrArg ZMod.val (inv_injective hInv)
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((hD i hi).2.trans_lt hp),Nat.mod_eq_of_lt ((hD j hj).2.trans_lt hp)] at hval
      exact hn hval
    · let t:=x+a j-(y+a i)
      have ht:0 < t:=by dsimp [t];omega
      have htb:t≤2*M:=by dsimp [t];omega
      have htcast:(t:ZMod p)=(x:ZMod p)+(a j:ZMod p)-((y:ZMod p)+(a i:ZMod p)):=by
        dsimp [t];rw [Nat.cast_sub hgt.le,Nat.cast_add,Nat.cast_add]
      apply hsep j hj i hi (Ne.symm hn) t ht htb
      rw [htcast]
      linear_combination -eq
  subst j
  have hdiff:((x:ZMod p)-(y:ZMod p))*(E:ZMod p)⁻¹=0:=by linear_combination eq
  have hc:(x:ZMod p)=(y:ZMod p):=sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (inv_ne_zero hEn))
  have hv:=congrArg ZMod.val hc
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega: x < p),Nat.mod_eq_of_lt (by omega: y < p)] at hv
  exact Prod.ext rfl hv

#print axioms inverse_grid_separated_product
end Erdos287
