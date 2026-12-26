import CanonicalHighProduct
import HighGridExactBridge
open scoped BigOperators
namespace Erdos287

/-- Stopping a descending sweep at threshold X leaves precisely
the quotient-LCM modulus, not the full integrality condition. -/
theorem stopping_grid_divides (M X N:ℕ) (hXM:X≤M)
    (h:∀ p∈canonicalHighPrimes M X,p^(canonicalHighDepth M X p)∣N) :
    Nat.lcmUpto M/Nat.lcmUpto X∣N := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply (canonical_high_product_iff M X N 0 hXM).mpr
  exact fun p hp=>Nat.modEq_zero_iff_dvd.mpr (h p hp)

/-- The surviving rational mass is on the complementary grid,
even when the unresolved small denominations are absent. -/
theorem stopped_mass_on_grid (M X:ℕ) (hXM:X≤M) (A:Finset ℕ)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (h:∀ p∈canonicalHighPrimes M X,p^(canonicalHighDepth M X p)∣(∑ n∈A,Nat.lcmUpto M/n)) :
    ∃ r:ℤ,(∑ n∈A,(1:ℚ)/n)=(r:ℚ)/Nat.lcmUpto X := by
  have hm:=stopping_grid_divides M X _ hXM h
  have hh:(∑ n∈A,Nat.lcmUpto M/n)≡(∑ n∈(∅:Finset ℕ),Nat.lcmUpto M/n) [MOD Nat.lcmUpto M/Nat.lcmUpto X] := by
    simpa using Nat.modEq_zero_iff_dvd.mpr hm
  obtain ⟨j,hj⟩:=quotient_lcm_mass_grid ∅ A M X hXM (by simp) hA hh
  exact ⟨j,by simpa using hj⟩

/-- Exact rounding on the residual grid needs only a strict
one-quantum error, but the size of X controls that quantum. -/
theorem stopped_mass_rounding (M X:ℕ) (hXM:X≤M) (A:Finset ℕ)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (h:∀ p∈canonicalHighPrimes M X,p^(canonicalHighDepth M X p)∣(∑ n∈A,Nat.lcmUpto M/n))
    (herr:|(∑ n∈A,(1:ℚ)/n)-1|<1/(Nat.lcmUpto X:ℚ)) :
    (∑ n∈A,(1:ℚ)/n)=1 := by
  obtain ⟨r,hr⟩:=stopped_mass_on_grid M X hXM A hA h
  have hC:(0:ℚ)<Nat.lcmUpto X:=by exact_mod_cast Nat.lcmUpto_pos X
  have he:(∑ n∈A,(1:ℚ)/n)-1=((r-(Nat.lcmUpto X:ℤ):ℤ):ℚ)/Nat.lcmUpto X := by
    rw [hr,Int.cast_sub,Int.cast_natCast,sub_div]
    field_simp
  rw [he,abs_div,abs_of_pos hC] at herr
  have hh:|((r-(Nat.lcmUpto X:ℤ):ℤ):ℚ)|<1:=(div_lt_div_iff_of_pos_right hC).mp herr
  have hzero:r-(Nat.lcmUpto X:ℤ)=0:=by
    have hz:=abs_lt.mp hh
    have h1:(-1:ℤ)<r-(Nat.lcmUpto X:ℤ):=by exact_mod_cast hz.1
    have h2:r-(Nat.lcmUpto X:ℤ)<1:=by exact_mod_cast hz.2
    omega
  rw [hzero,Int.cast_zero,zero_div] at he
  exact sub_eq_zero.mp he
#print axioms stopping_grid_divides
#print axioms stopped_mass_on_grid
#print axioms stopped_mass_rounding
end Erdos287
