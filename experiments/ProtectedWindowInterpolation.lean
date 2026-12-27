import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

def windowMass (w : ℕ→ℚ) (k i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k,w (i+j)

theorem window_mass_step (w : ℕ→ℚ) (k i : ℕ) :
    windowMass w k i-windowMass w k (i+1)=w i-w (i+k) := by
  unfold windowMass
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have he : i+1+k=i+(k+1) := by omega
    rw [he]
    linarith

theorem window_mass_antitone (w : ℕ→ℚ) (k i : ℕ)
    (hw : Antitone w) :
    windowMass w k (i+1)≤windowMass w k i := by
  have hh := window_mass_step w k i
  have he := hw (show i ≤ i + k by omega)
  linarith

theorem discrete_window_bracket (F : ℕ→ℚ) (n : ℕ) (T : ℚ)
    (hlo : F n≤T) (hhi : T≤F 0) :
    (∃ i≤n,F i=T) ∨ ∃ i<n,F (i+1)≤T ∧ T≤F i := by
  induction n with
  | zero => left; exact ⟨0,by omega,by linarith⟩
  | succ n ih =>
    by_cases h : F n≤T
    · rcases ih h with ⟨i,hi,he⟩|⟨i,hi,h1,h2⟩
      · left;exact ⟨i,by omega,he⟩
      · right;exact ⟨i,by omega,h1,h2⟩
    · right;exact ⟨n,by omega,hlo,by linarith⟩

/-- Any fixed count target mass bracketed by two sliding windows
can be realized by mixing their common sites and two boundary sites. -/
theorem protected_window_two_fractional (w : ℕ→ℚ) (k n : ℕ) (T : ℚ)
    (hlo : windowMass w k n≤T) (hhi : T≤windowMass w k 0) :
    (∃ i≤n,windowMass w k i=T) ∨
    ∃ i<n,∃ lam : ℚ, 0≤lam ∧ lam≤1 ∧
      lam*windowMass w k i+(1-lam)*windowMass w k (i+1)=T ∧
      T=windowMass w k (i+1)+lam*(w i-w (i+k)) := by
  rcases discrete_window_bracket (windowMass w k) n T hlo hhi with h|⟨i,hi,hl,hu⟩
  · exact Or.inl h
  · by_cases he : windowMass w k i=windowMass w k (i+1)
    · left; exact ⟨i,by omega,by linarith⟩
    · have hpos : 0<windowMass w k i-windowMass w k (i+1) := by
        rcases lt_or_gt_of_ne he with h|h <;> linarith
      let lam := (T-windowMass w k (i+1))/(windowMass w k i-windowMass w k (i+1))
      have hlam : lam*(windowMass w k i-windowMass w k (i+1))=T-windowMass w k (i+1) := by
        dsimp [lam]; field_simp
      have h0 : 0≤lam := by dsimp [lam]; exact div_nonneg (sub_nonneg.mpr hl) hpos.le
      have h1 : lam≤1 := by dsimp [lam]; apply (div_le_iff₀ hpos).mpr; linarith
      right
      refine ⟨i,hi,lam,h0,h1,?_,?_⟩
      · nlinarith only [hlam]
      · rw [←window_mass_step w k i]
        linarith

/-- Exact lattice bracketing: a pair of distinct integral grid
values strictly bracketing an integral target must differ by ≥2. -/
theorem integer_window_exact (F : ℕ→ℤ) (n : ℕ) (T : ℤ)
    (hlo : F n≤T) (hhi : T≤F 0)
    (hstep : ∀ i<n,F i-F (i+1)<2) :
    ∃ i≤n,F i=T := by
  induction n with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ n ih =>
    by_cases h : F n≤T
    · obtain ⟨i,hi,he⟩ := ih h (fun i hi=>hstep i (by omega))
      exact ⟨i,by omega,he⟩
    · have hs := hstep n (by omega)
      exact ⟨n+1,by omega,by omega⟩

#print axioms protected_window_two_fractional
#print axioms integer_window_exact
end Erdos287
