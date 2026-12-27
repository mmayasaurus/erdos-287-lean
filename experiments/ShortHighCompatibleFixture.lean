import CompactSeparatedToggle
import Mathlib.NumberTheory.Divisors
open scoped BigOperators
namespace Erdos287

def shortHighA : Finset ℕ := Finset.Icc 1060 1075\{1061,1063,1069,1074}
def shortHighR : Finset ℕ := {1065,1067,1071}
def shortHighD : ℕ := 179*1061*1063*1069
def shortHighL : ℕ := 22301292445892716621345649327447307025451916374696895671992338686455437058766827678063904374975639441947129110131909137313558712723328857759219106102294769136175053960778196723197371728398608157766213800692246130734433686179165229714592499202807964106072876845938743677500464282676124002417586761545288917059844144248133864347719534458832904818478843636865025479326095070038855113508604242629722741246588900398293825179127550827400424137121567176838768178334725352320000

theorem short_high_compatible_geometry :
    shortHighA⊆Finset.Icc 1060 1075 ∧ compactGapSafe shortHighA 1060 1075 ∧
      (∀ d∈shortHighR,1060<d∧d<1075∧d-1∈shortHighA∧d+1∈shortHighA) ∧
      (∀ d∈shortHighR,d+1∉shortHighR) := by
  refine ⟨by decide,?_,by decide,by decide⟩
  refine ⟨by decide,by decide,?_⟩
  intro i hi hu
  interval_cases i <;> decide

theorem short_high_compatible_arithmetic :
    shortHighD∣∑ d∈shortHighA,shortHighL/d ∧
      ∀ d∈shortHighR,shortHighD∣shortHighL/d := by
  decide +kernel

#print axioms short_high_compatible_geometry
#print axioms short_high_compatible_arithmetic
end Erdos287

namespace Erdos287
theorem short_high_compatible_toggle_fixture (T:Finset ℕ)
    (hT:T⊆shortHighR) :
    compactGapSafe (compactToggleSites shortHighA T) 1060 1075 ∧
      shortHighD∣∑ d∈compactToggleSites shortHighA T,shortHighL/d := by
  classical
  obtain ⟨ha,hg,hgeo,hsep⟩:=short_high_compatible_geometry
  obtain ⟨hin,hpres⟩:=short_high_compatible_arithmetic
  have hg':=compact_gap_safe_separated_toggle 1060 1075 shortHighA T ha hg
    (fun d hd hdn=>hsep d (hT hd) (hT hdn)) (fun d hd=>hgeo d (hT hd))
  refine ⟨hg'.2,?_⟩
  have hsum1:shortHighD∣∑ d∈shortHighA\T,shortHighL/d:=by
    have hp:shortHighD∣∑ d∈shortHighA∩T,shortHighL/d:=Finset.dvd_sum fun d hd=>hpres d (hT (Finset.mem_inter.mp hd).2)
    have he:∑ d∈shortHighA,shortHighL/d=(∑ d∈shortHighA\T,shortHighL/d)+(∑ d∈shortHighA∩T,shortHighL/d):=by
      have hsub:shortHighA∩T⊆shortHighA:=Finset.inter_subset_left
      have hEq:shortHighA\(shortHighA∩T)=shortHighA\T:=by ext d;simp
      simpa [hEq] using (Finset.sum_sdiff (f:=fun d=>shortHighL/d) hsub).symm
    rw [he] at hin
    have ht:=Nat.dvd_sub hin hp
    simpa using ht
  have hsum2:shortHighD∣∑ d∈T\shortHighA,shortHighL/d:=Finset.dvd_sum fun d hd=>hpres d (hT (Finset.mem_sdiff.mp hd).1)
  have hd:Disjoint (shortHighA\T) (T\shortHighA):=Finset.disjoint_left.mpr (fun d h1 h2=>(Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  unfold compactToggleSites
  rw [Finset.sum_union hd]
  exact dvd_add hsum1 hsum2
#print axioms short_high_compatible_toggle_fixture
end Erdos287
