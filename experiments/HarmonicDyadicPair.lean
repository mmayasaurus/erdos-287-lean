import Mathlib.Tactic
namespace Erdos287

/-- A harmonic triple with an odd singleton and even partners has
the same 2-adic divisibility at both partners. Direct modular proof:
if q divides one partner and gcd(x,q)=1, it divides the other. -/
theorem harmonic_pair_modulus (x y z q : ℕ)
    (he : x*(y+z)=y*z)
    (hc : Nat.Coprime x q) (hy : q∣y) : q∣z := by
  have h1 : q∣y*z := dvd_mul_of_dvd_left hy z
  rw [←he] at h1
  have hh : q∣y+z := hc.symm.dvd_of_dvd_mul_left h1
  exact (Nat.dvd_add_iff_right hy).mpr hh

/-- If one of the two partners is odd and the singleton is even,
the other partner shares every power of two dividing the singleton. -/
theorem harmonic_singleton_partner_modulus (x y z q : ℕ)
    (he : x*(y+z)=y*z)
    (hc : Nat.Coprime z q) (hx : q∣x) : q∣y := by
  have h1 : q∣x*(y+z) := dvd_mul_of_dvd_left hx _
  rw [he,mul_comm y z] at h1
  exact hc.symm.dvd_of_dvd_mul_left h1

theorem harmonic_partner_singleton_modulus (x y z q : ℕ)
    (he : x*(y+z)=y*z)
    (hc : Nat.Coprime z q) (hy : q∣y) : q∣x := by
  have hyz : Nat.Coprime (y+z) q := by
    rw [Nat.coprime_iff_gcd_eq_one] at *
    have h : Nat.gcd (y+z) q=Nat.gcd z q := by
      obtain ⟨k,rfl⟩ := hy
      rw [mul_comm,add_comm,Nat.gcd_comm (z+k*q) q,Nat.gcd_add_mul_right_right,Nat.gcd_comm q z]
    rw [h,hc]
  have h1 : q∣y*z := dvd_mul_of_dvd_left hy z
  rw [←he,mul_comm x] at h1
  exact hyz.symm.dvd_of_dvd_mul_left h1

/-- An odd carrier prime and a paired dyadic divisor give two
distinct positive multiples of the product, hence the upper bound. -/
theorem paired_high_dyadic_bound (p q y z M : ℕ)
    (hp : Nat.Coprime p q) (hy : 0<y) (hz : 0<z) (hne : y≠z)
    (hpy : p∣y) (hpz : p∣z) (hqy : q∣y) (hqz : q∣z)
    (hyM : y≤M) (hzM : z≤M) :
    2*(p*q)≤M := by
  have hdy : p*q∣y := hp.mul_dvd_of_dvd_of_dvd hpy hqy
  have hdz : p*q∣z := hp.mul_dvd_of_dvd_of_dvd hpz hqz
  obtain ⟨k,hk⟩ := hdy
  obtain ⟨l,hl⟩ := hdz
  have hkl : k≠l := by intro h; apply hne; rw [hk,hl,h]
  have hkpos : 0<k := by
    by_contra! h
    have hh : k=0 := by omega
    rw [hh,mul_zero] at hk
    omega
  have hlpos : 0<l := by
    by_contra! h
    have hh : l=0 := by omega
    rw [hh,mul_zero] at hl
    omega
  have h2 : 2≤k∨2≤l := by omega
  rcases h2 with h|h
  · exact (by simpa [mul_comm] using Nat.mul_le_mul_left (p*q) h : 2*(p*q)≤(p*q)*k).trans (hk ▸ hyM)
  · exact (by simpa [mul_comm] using Nat.mul_le_mul_left (p*q) h : 2*(p*q)≤(p*q)*l).trans (hl ▸ hzM)

#print axioms harmonic_pair_modulus
#print axioms harmonic_partner_singleton_modulus
#print axioms paired_high_dyadic_bound
end Erdos287
