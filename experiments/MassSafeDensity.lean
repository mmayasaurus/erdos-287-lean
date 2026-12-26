import SafeDensity
open scoped BigOperators
/-- Exact mass upper bound supplies a lower bound on selected cardinality. -/
theorem mass_one_count (S : Finset ℕ) (a : ℕ)
    (ha : 0<a) (hS : ∀ d∈S,a≤d)
    (hMass : ∑ d∈S,(1:ℚ)/d=1) :
    a≤S.card := by
  have haQ : 0<(a:ℚ) := by exact_mod_cast ha
  have hh : ∑ d∈S,(1:ℚ)/d≤∑ _∈S,(1:ℚ)/a := by
    apply Finset.sum_le_sum
    intro d hd
    have hda : (a:ℚ)≤(d:ℚ) := by exact_mod_cast hS d hd
    exact one_div_le_one_div_of_le haQ hda
  rw [hMass] at hh
  simp at hh
  have hq := (le_div_iff₀ haQ).mp hh
  exact_mod_cast (by simpa using hq : (a:ℚ)≤(S.card:ℚ))
#print axioms mass_one_count
/-- A genuine exact-sum-one candidate with large enough first endpoint
must have a quantitative number of safely removable interior sites. -/
theorem mass_safe_density (S : Finset ℕ) (a b : ℕ)
    (ha : 0<a) (hab : a≤b) (hS : S⊆Finset.Icc a b)
    (hg : gapSafe S a b) (hMass : ∑ d∈S,(1:ℚ)/d=1) :
    3*a≤(safeInterior S a b).card+2*(b-a+1)+2 := by
  have hcount := mass_one_count S a ha (fun d hd=>(Finset.mem_Icc.mp (hS hd)).1) hMass
  have h := safe_density_actual S a b hab hS hg
  omega
#print axioms mass_safe_density
