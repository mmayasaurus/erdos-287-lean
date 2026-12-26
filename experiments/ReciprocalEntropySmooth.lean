import ReciprocalNumeratorEntropy
import FrozenSupportActual
open scoped BigOperators
namespace Erdos287

/-- Smooth sites are exactly those whose prime divisors lie below Y. -/
def smoothSites (K Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun n=>∀ p∈n.primeFactors,p≤Y)

def largePrimes (K Y : ℕ) : Finset ℕ :=
  (Finset.Icc (Y+1) K).filter Nat.Prime

theorem smooth_complement_covered (K Y : ℕ) :
    ∀ n∈Finset.Icc 1 K\smoothSites K Y,
      ∃ p∈largePrimes K Y,p∣n := by
  classical
  intro n hn
  obtain ⟨hnK,hnV⟩ := Finset.mem_sdiff.mp hn
  have hno : ¬∀ p∈n.primeFactors,p≤Y := by
    intro h
    exact hnV (Finset.mem_filter.mpr ⟨hnK,h⟩)
  push_neg at hno
  obtain ⟨p,hp,hY⟩ := hno
  have hn0 : n≠0 := by have hh := (Finset.mem_Icc.mp hnK).1; omega
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hpk := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (Finset.mem_Icc.mp hnK).2
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hpk⟩,hpprime⟩,hd⟩

/-- The lcm of all smooth sites supplies the exact denominator grid.
    This is a numerical expression in K and Y, no arbitrary choice
    of weights or subset is required. -/
theorem smooth_reciprocal_entropy (K Y : ℕ) :
    let V := smoothSites K Y
    let D := V.lcm id
    (subsetValues (Finset.Icc 1 K) (fun n=>(1:ℚ)/n)).card ≤
      ((∑ n∈V,D/n)+1)*2^(∑ p∈largePrimes K Y,K/p) := by
  classical
  dsimp only
  let V := smoothSites K Y
  let D := V.lcm id
  have hV : V⊆Finset.Icc 1 K := Finset.filter_subset _ _
  have he : Finset.Icc 1 K∩V=V := Finset.inter_eq_right.mpr hV
  have hD : 0<D := by
    apply Nat.pos_of_ne_zero
    dsimp [D]
    rw [Finset.lcm_eq_zero_iff]
    push_neg
    intro n hn
    have hh := (Finset.mem_Icc.mp (hV hn)).1
    simpa using (show n≠0 by omega)
  apply reciprocal_entropy_large_prime K D (∑ n∈V,D/n) (largePrimes K Y) V hD
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  · rw [he]
    intro n hn
    have hh := (Finset.mem_Icc.mp (hV hn)).1
    exact ⟨by omega,Finset.dvd_lcm (f:=id) hn⟩
  · rw [he]
  · exact smooth_complement_covered K Y

#print axioms smooth_complement_covered
#print axioms smooth_reciprocal_entropy
end Erdos287
