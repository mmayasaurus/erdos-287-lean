module

public import FrontierArithmetic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace Erdos287
theorem primePower_dvd_sub_one_of_witness (n r f j a fuel : Nat)
    (hn : 1 < n) (hr : r.Prime) (hf : f.Prime)
    (hrn : r ∣ n) (hF : f^(j+1) ∣ n-1) (hbound : n-1 < 2^fuel)
    (hfull : powModFuel a n fuel (n-1) = 1)
    (hshort : Nat.gcd (powModFuel a n fuel ((n-1)/f)+n-1) n = 1) :
    f^(j+1) ∣ r-1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact f.Prime := ⟨hf⟩
  rw [powModFuel_correct _ _ _ _ hbound] at hfull
  rw [powModFuel_correct _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hbound)] at hshort
  let t := (n-1)/f^(j+1)
  have ht : t*f^(j+1) = n-1 := Nat.div_mul_cancel hF
  have ht' : t*f^j = (n-1)/f := by
    rw [← ht, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hf.pos]
  let x : ZMod r := (a:ZMod r)^t
  have hxFull : x ^ f^(j+1) = 1 := by
    change ((a:ZMod r)^t)^f^(j+1) = 1
    rw [← pow_mul,ht, ← Nat.cast_pow]
    suffices hh : (a^(n-1) : Nat) ≡ 1 [MOD r] by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hh
    exact (show a^(n-1) ≡ 1 [MOD n] by simpa [Nat.ModEq,Nat.mod_eq_of_lt hn] using hfull).of_dvd hrn
  have hxShort : x ^ f^j ≠ 1 := by
    intro h
    change ((a:ZMod r)^t)^f^j = 1 at h
    rw [← pow_mul,ht', ← Nat.cast_pow] at h
    have m := (ZMod.natCast_eq_natCast_iff (a^((n-1)/f)) 1 r).1 (by simpa only [Nat.cast_one] using h)
    have e : (a^((n-1)/f)%n)%r = 1 := by
      rw [Nat.mod_mod_of_dvd _ hrn]
      simpa [Nat.ModEq,Nat.mod_eq_of_lt hr.one_lt] using m
    let b := a^((n-1)/f)%n+n
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hbr : b ≡ 1 [MOD r] := by
      change b%r = 1%r
      dsimp [b]
      rw [Nat.add_mod, e, Nat.mod_eq_zero_of_dvd hrn]
    have hd : r ∣ b-1 := Nat.modEq_zero_iff_dvd.mp (hbr.sub hb (by decide) (Nat.ModEq.refl 1))
    have gg := Nat.dvd_gcd hd hrn
    change Nat.gcd (b-1) n = 1 at hshort
    rw [hshort] at gg
    have := Nat.le_of_dvd (by decide : 0 < 1) gg
    have := hr.one_lt
    omega
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx,zero_pow (Nat.ne_of_gt (Nat.pow_pos hf.pos))] at hxFull
    exact zero_ne_one hxFull
  rw [← orderOf_eq_prime_pow hxShort hxFull]
  exact ZMod.orderOf_dvd_card_sub_one hx0
#print axioms primePower_dvd_sub_one_of_witness
end Erdos287
