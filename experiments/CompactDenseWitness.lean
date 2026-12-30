import CompactDenseShortMenu
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000

def witnessCheck (p:ℕ) (ks ws:List ℕ):Bool :=
  match ks,ws with
  | [],[]=>true
  | k::ks,w::ws=> ((k*w)%p==1) && (w<p) && witnessCheck p ks ws
  | _,_=>false

theorem witnessCheck_sound (p:ℕ) (hp:p.Prime) (ks ws:List ℕ)
    (h:witnessCheck p ks ws=true):
    ws=ks.map (fun k:ℕ=>((k:ZMod p)⁻¹).val) := by
  letI : Fact p.Prime:=⟨hp⟩
  letI : NeZero p:=⟨hp.ne_zero⟩
  induction ks generalizing ws with
  | nil=>cases ws <;> simp [witnessCheck] at *
  | cons k ks ih=>
    cases ws with
    | nil=>simp [witnessCheck] at h
    | cons w ws=>
      simp only [witnessCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      have hm:(k:ZMod p)*(w:ZMod p)=1:=by
        rw [←Nat.cast_mul,← ZMod.natCast_mod]
        simp [h.1.1]
      have hk:(k:ZMod p)≠0:=by intro hz;rw [hz,zero_mul] at hm;exact zero_ne_one hm
      have he:(w:ZMod p)=(k:ZMod p)⁻¹:=by
        apply (mul_left_cancel₀ hk)
        rw [hm,mul_inv_cancel₀ hk]
      have hw:w=((k:ZMod p)⁻¹).val:=by rw [←he,ZMod.val_natCast_of_lt h.1.2]
      simp [hw,ih ws h.2]

def denseWitnessCheck (p:ℕ) (ws:List ℕ):Bool :=
  witnessCheck p ((denseList p).take 16) ws && (Erdos287.bitReach p ws==2^p-1)

theorem denseWitnessFull (p:ℕ) (hp:p.Prime) (ws:List ℕ) (h:denseWitnessCheck p ws=true):
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  simp only [denseWitnessCheck,Bool.and_eq_true,beq_iff_eq] at h
  have he:=witnessCheck_sound p hp ((denseList p).take 16) ws h.1
  apply denseShortFull p hp
  unfold denseShortBits
  rw [←he]
  exact h.2

#print axioms denseWitnessFull
end Erdos287.FreeLayerLift
