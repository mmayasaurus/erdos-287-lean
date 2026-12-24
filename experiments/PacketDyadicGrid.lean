module
public import PacketCountGrid
public import PacketLatticeBarrier
@[expose] public section
namespace Erdos287
/-- The same denominator-grid argument works on an arbitrary
nonnegative numerator, including the binary-weighted sum of sites. -/
theorem dyadic_packet_numerator_grid (k H bits B : Nat) (v : Rat)
    (hH : 0<H) (hB : v.den∣B)
    (hs : ((k+bits:Nat):Rat)/H+v=1) :
    H/H.gcd B∣k+bits :=
  packet_count_lattice (k+bits) H B v hH hB hs

/-- A single packet denominator d and all dyadic multiples up to
H=d*2^r admit a common scaled numerator. The packet contributes
k*2^r; the binary choices at the dyadic sites contribute bits.
If the complement loses a power of two, the corresponding low
binary digits must vanish (when r covers that power). -/
theorem dyadic_packet_tail_zero (k bits d r e B : Nat) (v : Rat)
    (hd : 0<d) (he : e≤r)
    (hB : v.den∣B)
    (hgap : 2^e∣(d*2^r)/(d*2^r).gcd B)
    (hbits : bits<2^e)
    (hs : (((k*2^r+bits:Nat):Rat)/(d*2^r))+v=1) :
    bits=0 := by
  have hD : 0<d*2^r := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have h := dyadic_packet_numerator_grid (k*2^r) (d*2^r) bits B v hD hB (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hs)
  have hdiv := dvd_trans hgap h
  have hpow : 2^e∣(2:Nat)^r := pow_dvd_pow _ he
  have hk : 2^e∣k*2^r := dvd_mul_of_dvd_right hpow k
  have hb : 2^e∣bits := Nat.dvd_of_mod_eq_zero (by have hm := Nat.mod_eq_zero_of_dvd hdiv; rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hk, Nat.zero_add, Nat.mod_mod] at hm; exact hm)
  by_contra hne
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hb
  omega

/-- Unlike the low digits, if the packet itself contributes a
nonzero residue at the same level, it determines the low digits
uniquely within a complete residue interval. -/
theorem dyadic_packet_tail_unique (u x y L : Nat)
    (hx : x<L) (hy : y<L) (h1 : L∣u+x) (h2 : L∣u+y) :
    x=y := by
  have h1' := Nat.mod_eq_zero_of_dvd h1
  have h2' := Nat.mod_eq_zero_of_dvd h2
  have hxy : (u+x)%L=(u+y)%L := h1'.trans h2'.symm
  have hmod : x%L=y%L := (Nat.ModEq.add_left_cancel' u hxy)
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hmod

#print axioms dyadic_packet_numerator_grid
#print axioms dyadic_packet_tail_zero
#print axioms dyadic_packet_tail_unique
end Erdos287
