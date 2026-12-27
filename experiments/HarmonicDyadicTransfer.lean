import HarmonicDyadicPair
import HarmonicParitySCC
namespace Erdos287

/-- An odd site is coprime to every dyadic power. -/
theorem odd_coprime_dyadic (x e : ℕ) (hx : Odd x) :
    Nat.Coprime x (2^e) := by
  have h : Nat.Coprime x 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : x.gcd 2∣2 := Nat.gcd_dvd_right _ _
    have hpos : 0<x.gcd 2 := Nat.gcd_pos_of_pos_right _ (by decide)
    have hle := Nat.le_of_dvd (by decide : 0<2) hd
    have hh := Nat.gcd_dvd_left x 2
    by_contra hn
    have he : x.gcd 2=2 := by omega
    rw [he] at hh
    have h1 := Nat.odd_iff.mp hx
    have h2 := Nat.dvd_iff_mod_eq_zero.mp hh
    omega
  exact h.pow_right _

/-- For each possible odd site, any distinct even pair has exactly
the same divisibility by powers of two. -/
theorem harmonic_dyadic_pair_iff (x y z e : ℕ) (he:x*(y+z)=y*z) :
    (Odd x→(2^e∣y ↔ 2^e∣z)) ∧
    (Odd y→(2^e∣x ↔ 2^e∣z)) ∧
    (Odd z→(2^e∣x ↔ 2^e∣y)) := by
  have hswap : x*(z+y)=z*y := by rw [add_comm z y,mul_comm z y];exact he
  refine ⟨?_,?_,?_⟩
  · intro hx
    exact ⟨harmonic_pair_modulus x y z _ he (odd_coprime_dyadic x e hx),
      harmonic_pair_modulus x z y _ hswap (odd_coprime_dyadic x e hx)⟩
  · intro hy
    exact ⟨harmonic_singleton_partner_modulus x z y _ hswap (odd_coprime_dyadic y e hy),
      harmonic_partner_singleton_modulus x z y _ hswap (odd_coprime_dyadic y e hy)⟩
  · intro hz
    exact ⟨harmonic_singleton_partner_modulus x y z _ he (odd_coprime_dyadic z e hz),
      harmonic_partner_singleton_modulus x y z _ he (odd_coprime_dyadic z e hz)⟩

/-- A contacted harmonic cycle block has an odd site. Every other
site divisible by 2^e must have a second such site. If the three
sites share an odd prime p, this forbids upper dyadic layers. -/
theorem harmonic_cyclic_block_dyadic_bound
    (p x y z M e d : ℕ) (hp : Odd p)
    (hpos : 0<x∧0<y∧0<z)
    (hb : x≤M∧y≤M∧z≤M)
    (hdist : x≠y∧x≠z∧y≠z)
    (he : x*(y+z)=y*z)
    (hdiv : p∣x ∧ p∣y ∧ p∣z)
    (hodd : Odd x∨Odd y∨Odd z)
    (hd : d=x∨d=y∨d=z) (hdy : 2^e∣d) (hepos : 0<e) :
    2*(p*2^e)≤M := by
  have hpc := odd_coprime_dyadic p e hp
  have hnot (n:ℕ) (ho : Odd n) (hn : 2^e∣n) : False := by
    have h2 : 2∣2^e := by
      cases e with
      | zero => omega
      | succ e => rw [pow_succ]; exact dvd_mul_left 2 _
    have h1 := Nat.odd_iff.mp ho
    have h0 := Nat.dvd_iff_mod_eq_zero.mp (h2.trans hn)
    omega
  obtain ⟨hx,hy,hz⟩ := harmonic_dyadic_pair_iff x y z e he
  rcases hodd with ho|ho|ho <;> rcases hd with hd1|hd1|hd1 <;> rw [hd1] at hdy
  · exact False.elim (hnot _ ho hdy)
  · exact paired_high_dyadic_bound p _ y z M hpc hpos.2.1 hpos.2.2 hdist.2.2 hdiv.2.1 hdiv.2.2 hdy ((hx ho).mp hdy) hb.2.1 hb.2.2
  · exact paired_high_dyadic_bound p _ y z M hpc hpos.2.1 hpos.2.2 hdist.2.2 hdiv.2.1 hdiv.2.2 ((hx ho).mpr hdy) hdy hb.2.1 hb.2.2
  · exact paired_high_dyadic_bound p _ x z M hpc hpos.1 hpos.2.2 hdist.2.1 hdiv.1 hdiv.2.2 hdy ((hy ho).mp hdy) hb.1 hb.2.2
  · exact False.elim (hnot _ ho hdy)
  · exact paired_high_dyadic_bound p _ x z M hpc hpos.1 hpos.2.2 hdist.2.1 hdiv.1 hdiv.2.2 ((hy ho).mpr hdy) hdy hb.1 hb.2.2
  · exact paired_high_dyadic_bound p _ x y M hpc hpos.1 hpos.2.1 hdist.1 hdiv.1 hdiv.2.1 hdy ((hz ho).mp hdy) hb.1 hb.2.1
  · exact paired_high_dyadic_bound p _ x y M hpc hpos.1 hpos.2.1 hdist.1 hdiv.1 hdiv.2.1 ((hz ho).mpr hdy) hdy hb.1 hb.2.1
  · exact False.elim (hnot _ ho hdy)

#print axioms harmonic_dyadic_pair_iff
#print axioms harmonic_cyclic_block_dyadic_bound
end Erdos287
