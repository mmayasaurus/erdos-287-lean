import CompactDenseShortMenu
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

def denseWeight (p k:ℕ):ℕ:=((Nat.gcdA (k%p) p)%p).toNat

theorem denseWeight_eq (p:ℕ) (hp:0<p) (k:ℕ):
    denseWeight p k=((k:ZMod p)⁻¹).val:=by
  letI : NeZero p:=⟨hp.ne'⟩
  cases p with
  | zero=>omega
  | succ p=>
    change denseWeight (p+1) k=((Nat.gcdA ((k:ZMod (p+1)).val) (p+1):ℤ):ZMod (p+1)).val
    rw [ZMod.val_natCast]
    have h:=ZMod.val_intCast (n:=p+1) (Nat.gcdA (k%(p+1)) (p+1))
    exact_mod_cast (congrArg Int.toNat h).symm

def denseQuickBits (p:ℕ):ℕ:=Erdos287.bitReach p (((denseList p).take 16).map (denseWeight p))

theorem denseQuickFull (p:ℕ) (hp:p.Prime) (h:denseQuickBits p=2^p-1):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  apply denseShortFull p hp
  have he:denseQuickBits p=denseShortBits p:=by
    unfold denseQuickBits denseShortBits
    congr 1
    exact List.map_congr_left (fun k _=>denseWeight_eq p hp.pos k)
  exact he ▸ h

#print axioms denseQuickFull
end Erdos287.FreeLayerLift
