import SupportUnitActual
import Mathlib.Data.Rat.Lemmas
open scoped BigOperators
namespace Erdos287

/-- Dividing supported integers cannot introduce new prime factors
    in the reduced rational numerator or denominator. -/
theorem rational_support_divInt (S : Finset ℕ) (a b : ℤ)
    (ha:a≠0) (hb:b≠0)
    (hA:supportedNat S a.natAbs) (hB:supportedNat S b.natAbs) :
    supportedRat S (Rat.divInt a b) := by
  have ha' : a.natAbs≠0 := by simpa using ha
  have hb' : b.natAbs≠0 := by simpa using hb
  have hn : (Rat.divInt a b).num.natAbs∣a.natAbs := Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb)
  have hd : (Rat.divInt a b).den∣b.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
    simpa using h
  exact ⟨fun p hp=>hA p (primeFactors_divisor _ _ ha' hn hp),
    fun p hp=>hB p (primeFactors_divisor _ _ hb' hd hp)⟩

theorem actual_neighbor_rational_support (S : Finset ℕ) (a b : ℕ)
    (ha:0<a) (hab:a<b) (hgap:b≤a+2)
    (hA:supportedNat S a) (hB:supportedNat S b) :
    supportedRat (insert 2 S) (unitPairCode (a,b)).2.1 ∧
    supportedRat (insert 2 S) (unitPairCode (a,b)).2.2 ∧
    (unitPairCode (a,b)).2.1+(unitPairCode (a,b)).2.2=1 := by
  have h := unit_pair_nat_support S a b ha hab hgap hA hB
  dsimp only at h
  have hb:0<b:=ha.trans hab
  have hd:0<b-a:=Nat.sub_pos_of_lt hab
  have hdi : ((b-a:ℕ):ℤ)≠0 := by exact_mod_cast hd.ne'
  refine ⟨?_,?_,h.2.2.2⟩
  · change supportedRat (insert 2 S) (-(a:ℚ)/(b-a:ℕ))
    have hq := rational_support_divInt (insert 2 S) (-(a:ℤ)) (b-a:ℕ)
      (by exact_mod_cast (neg_ne_zero.mpr (show (a:ℤ)≠0 by exact_mod_cast ha.ne'))) hdi
      (by simpa [supportedNat] using h.1) (by simpa [supportedNat] using h.2.2.1)
    simpa [Rat.divInt_eq_div] using hq
  · change supportedRat (insert 2 S) ((b:ℚ)/(b-a:ℕ))
    have hq := rational_support_divInt (insert 2 S) (b:ℤ) (b-a:ℕ)
      (by exact_mod_cast hb.ne') hdi (by simpa [supportedNat] using h.2.1)
      (by simpa [supportedNat] using h.2.2.1)
    simpa [Rat.divInt_eq_div] using hq

#print axioms rational_support_divInt
#print axioms actual_neighbor_rational_support
end Erdos287
