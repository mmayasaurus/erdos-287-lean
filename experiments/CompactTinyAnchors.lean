import CompactTinyRowLift
import CompactPeriodAlign
import Mathlib.FieldTheory.Finite.Basic
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- Fermat's theorem protects both neighbors of a small prime's top site
against every targeted prime larger than 5. -/
theorem prime_anchor_avoid (p q e:ℕ) (hp:p=3∨p=5) (hq:q.Prime) (h7:7≤q)
    (hperiod:q-1∣e+1):
    ¬q∣p^e+1 ∧ ¬q∣(p^e-1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hp0:(p:ZMod q)≠0:=by
    intro h
    have hd: q∣p:=(ZMod.natCast_eq_zero_iff _ _).mp h
    have :=Nat.le_of_dvd (show 0<p by omega) hd
    omega
  obtain ⟨k,hk⟩:=hperiod
  have hpow:(p:ZMod q)^(e+1)=1:=by
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one hp0,one_pow]
  rw [pow_succ] at hpow
  have hp1:p^e≥1:=by have :=pow_pos (show 0<p by omega) e;omega
  constructor
  · intro hd
    have hz:((p^e+1:ℕ):ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have hneg:(p:ZMod q)^e= -1:=by exact eq_neg_of_add_eq_zero_left hz
    rw [hneg,neg_mul,one_mul] at hpow
    have hz2:((p+1:ℕ):ZMod q)=0:=by push_cast;linear_combination -hpow
    have :=Nat.le_of_dvd (show 0<p+1 by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz2)
    omega
  · intro hd
    have hz:((p^e-1:ℕ):ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hp1,Nat.cast_pow,Nat.cast_one] at hz
    have hpos:(p:ZMod q)^e=1:=sub_eq_zero.mp hz
    rw [hpos,one_mul] at hpow
    have hz2:((p-1:ℕ):ZMod q)=0:=by rw [Nat.cast_sub (show 1≤p by omega),Nat.cast_one,hpow,sub_self]
    have :=Nat.le_of_dvd (show 0<p-1 by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz2)
    omega

theorem three_anchor_avoid_five (e:ℕ) (h:4∣e+1): ¬5∣3^e+1 ∧ ¬5∣(3^e-1) := by
  have hp:(3:ZMod 5)^4=1:=by decide
  obtain ⟨k,hk⟩:=h
  have hpow:(3:ZMod 5)^(e+1)=1:=by rw [hk,pow_mul,hp,one_pow]
  rw [pow_succ] at hpow
  have hc:(3:ZMod 5)^e=2:=by calc
    _ = (3:ZMod 5)^e*3*2 := by rw [mul_assoc,show (3:ZMod 5)*2=1 by decide,mul_one]
    _ = 2 := by rw [hpow,one_mul]
  have hpos:1≤3^e:=by have :=pow_pos (by decide:0<3) e;omega
  constructor
  · intro hd
    have hz:((3^e+1:ℕ):ZMod 5)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [hc] at hz
    exact (by decide: (2:ZMod 5)+1≠0) hz
  · intro hd
    have hz:((3^e-1:ℕ):ZMod 5)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hpos,Nat.cast_pow,Nat.cast_one] at hz
    change (3:ZMod 5)^e-1=0 at hz
    rw [hc] at hz
    exact (by decide: (2:ZMod 5)-1≠0) hz

theorem five_anchor_small_moduli (e:ℕ) (h:12∣e+1):
    ¬3∣(5^e-1) ∧ ¬9∣5^e+1 ∧ ¬4∣5^e+1 := by
  obtain ⟨k,hk⟩:=h
  have hpow9:(5:ZMod 9)^(e+1)=1:=by rw [hk,pow_mul,show (5:ZMod 9)^12=1 by decide,one_pow]
  have hpow4:(5:ZMod 4)^(e+1)=1:=by rw [hk,pow_mul,show (5:ZMod 4)^12=1 by decide,one_pow]
  have hpow3:(5:ZMod 3)^(e+1)=1:=by rw [hk,pow_mul,show (5:ZMod 3)^12=1 by decide,one_pow]
  rw [pow_succ] at hpow9 hpow4 hpow3
  have hc9:(5:ZMod 9)^e=2:=by calc
    _ = (5:ZMod 9)^e*5*2 := by rw [mul_assoc,show (5:ZMod 9)*2=1 by decide,mul_one]
    _ = 2 := by rw [hpow9,one_mul]
  have hc4:(5:ZMod 4)^e=1:=by rw [show (5:ZMod 4)=1 by decide,one_pow]
  have hc3:(5:ZMod 3)^e=2:=by calc
    _ = (5:ZMod 3)^e*5*2 := by rw [mul_assoc,show (5:ZMod 3)*2=1 by decide,mul_one]
    _ = 2 := by rw [hpow3,one_mul]
  have hpos:1≤5^e:=by have :=pow_pos (by decide:0<5) e;omega
  refine ⟨?_,?_,?_⟩
  · intro hd
    have hz:((5^e-1:ℕ):ZMod 3)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hpos,Nat.cast_pow,Nat.cast_one] at hz
    change (5:ZMod 3)^e-1=0 at hz
    rw [hc3] at hz
    exact (by decide: (2:ZMod 3)-1≠0) hz
  · intro hd
    have hz:((5^e+1:ℕ):ZMod 9)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [hc9] at hz
    exact (by decide: (2:ZMod 9)+1≠0) hz
  · intro hd
    have hz:((5^e+1:ℕ):ZMod 4)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [hc4] at hz
    exact (by decide: (1:ZMod 4)+1≠0) hz

#print axioms prime_anchor_avoid
#print axioms three_anchor_avoid_five
#print axioms five_anchor_small_moduli
end Erdos287.FreeLayerLift
