import MassSafeDensity
open scoped BigOperators
/-- For positive reciprocal weights the total lost mass from holes
bounds their cardinality times the endpoint reciprocal. -/
theorem hole_mass_lower (S : Finset ℕ) (a b : ℕ)
    (ha : 0<a) (hab : a≤b) :
    ((holes S a b).card:ℚ)/b ≤ ∑ d∈holes S a b,(1:ℚ)/d := by
  have hb : 0<b := by omega
  have h : ∀ d∈holes S a b,0<d ∧ d≤b := by
    intro d hd
    obtain ⟨hI,_⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨ha',hb'⟩ := Finset.mem_Icc.mp hI
    exact ⟨by omega,hb'⟩
  calc
    _ = ∑ _∈holes S a b,(1:ℚ)/b := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hpos : 0<(d:ℚ) := by exact_mod_cast (h d hd).1
      have hle : (d:ℚ)≤b := by exact_mod_cast (h d hd).2
      exact one_div_le_one_div_of_le hpos hle
#print axioms hole_mass_lower
/-- Combining the exact omitted mass with the density count gives
a sufficient lower bound on safe removals in terms of harmonic mass. -/
theorem safe_mass_holes (S : Finset ℕ) (a b : ℕ)
    (ha : 0<a) (hab : a≤b) (hS : S⊆Finset.Icc a b) (hg : gapSafe S a b)
    (hm : ∑ d∈S,(1:ℚ)/d=1) :
    ((b-a+1:ℕ):ℚ) ≤ (safeInterior S a b).card+2+
      3*(b:ℚ)*((∑ d∈Finset.Icc a b,(1:ℚ)/d)-1) := by
  have hh := hole_mass_lower S a b ha hab
  have hs := Finset.sum_sdiff (f:=fun d : ℕ=>(1:ℚ)/d) hS
  rw [hm] at hs
  change (∑ d∈holes S a b,(1:ℚ)/d)+1= _ at hs
  have hb : 0<(b:ℚ) := by exact_mod_cast (show 0<b by omega)
  have hbound := (div_le_iff₀ hb).mp hh
  have hcard := Finset.card_sdiff_of_subset hS
  rw [Nat.card_Icc] at hcard
  have hsub := Finset.card_le_card hS
  rw [Nat.card_Icc] at hsub
  have hsafe := safe_density_actual S a b hab hS hg
  have hn : (b-a+1:ℕ)≤(safeInterior S a b).card+2+3*(holes S a b).card := by
    unfold holes
    omega
  have hnq : ((b-a+1:ℕ):ℚ)≤(safeInterior S a b).card+2+3*(holes S a b).card := by exact_mod_cast hn
  have hh' : ((holes S a b).card:ℚ) ≤ (b:ℚ)*((∑ d∈Finset.Icc a b,(1:ℚ)/d)-1) := by
    rw [←hs]
    simpa [mul_comm] using hbound
  linarith
#print axioms safe_mass_holes
