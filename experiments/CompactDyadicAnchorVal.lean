import CompactAdaptedAnchorAvoid
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
theorem anchor_not_eight (e:ℕ→ℕ) (h3:12∣e 3+1) (h5:12∣e 5+1):
    ∀ d∈anchorSet e,¬8∣d := by
  have hp3:(3:ZMod 8)^12=1:=by decide
  have hp5:(5:ZMod 8)^12=1:=by decide
  obtain ⟨k,hk⟩:=h3
  obtain ⟨l,hl⟩:=h5
  have hpow3:(3:ZMod 8)^(e 3+1)=1:=by rw [hk,pow_mul,hp3,one_pow]
  have hpow5:(5:ZMod 8)^(e 5+1)=1:=by rw [hl,pow_mul,hp5,one_pow]
  rw [pow_succ] at hpow3 hpow5
  have hc3:(3:ZMod 8)^(e 3)=3:=by calc
    _=(3:ZMod 8)^(e 3)*3*3:=by rw [mul_assoc,show (3:ZMod 8)*3=1 by decide,mul_one]
    _=3:=by rw [hpow3,one_mul]
  have hc5:(5:ZMod 8)^(e 5)=5:=by calc
    _=(5:ZMod 8)^(e 5)*5*5:=by rw [mul_assoc,show (5:ZMod 8)*5=1 by decide,mul_one]
    _=5:=by rw [hpow5,one_mul]
  have hp3':1≤3^(e 3):=by have :=pow_pos (by decide:0<3) (e 3);omega
  have hp5':1≤5^(e 5):=by have :=pow_pos (by decide:0<5) (e 5);omega
  intro d hd hdiv
  simp [anchorSet] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · have hz:((3^(e 3)-1:ℕ):ZMod 8)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [Nat.cast_sub hp3',Nat.cast_pow,Nat.cast_one] at hz
    change (3:ZMod 8)^(e 3)-1=0 at hz
    rw [hc3] at hz
    exact (by decide:(3:ZMod 8)-1≠0) hz
  · have hz:((3^(e 3)+1:ℕ):ZMod 8)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    rw [hc3] at hz
    exact (by decide:(3:ZMod 8)+1≠0) hz
  · have hz:((5^(e 5)-1:ℕ):ZMod 8)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [Nat.cast_sub hp5',Nat.cast_pow,Nat.cast_one] at hz
    change (5:ZMod 8)^(e 5)-1=0 at hz
    rw [hc5] at hz
    exact (by decide:(5:ZMod 8)-1≠0) hz
  · have hz:((5^(e 5)+1:ℕ):ZMod 8)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    rw [hc5] at hz
    exact (by decide:(5:ZMod 8)+1≠0) hz

#print axioms anchor_not_eight
end Erdos287.FreeLayerLift.AdaptedMenuFamily
