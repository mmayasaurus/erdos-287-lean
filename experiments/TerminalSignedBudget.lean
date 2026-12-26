import TerminalDigitBudget
import TerminalStoppingGrid
open scoped BigOperators
namespace Erdos287

/-- The residual numerator after stopping at an LCM grid cannot be
corrected by individual eligible sites beyond the triangular weight budget,
even if arbitrary signed changes are allowed. -/
theorem terminal_signed_budget (a B:ℕ) (ha:0<a) (hB:0<B)
    (C:Finset ℕ) (hC:∀ c∈C,0<c ∧ c∣B ∧ a≤c)
    (s:ℕ→ℤ) (hs:∀ c∈C, |s c|≤1) :
    2*|∑ c∈C,s c*((B/c:ℕ):ℤ)| ≤ ((B/a)*(B/a+1):ℕ) := by
  have hb:=terminal_weight_sum 1 0 a B ha hB C (by simpa using hC)
  simp at hb
  have hsum : |∑ c∈C,s c*((B/c:ℕ):ℤ)|≤∑ c∈C,((B/c:ℕ):ℤ) := by
    calc
      _ ≤ ∑ c∈C,|s c*((B/c:ℕ):ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c∈C,((B/c:ℕ):ℤ) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤(B/c:ℕ))]
        simpa using mul_le_mul_of_nonneg_right (hs c hc) (by positivity : (0:ℤ)≤(B/c:ℕ))
  have hc : (2:ℤ)*(∑ c∈C,((B/c:ℕ):ℤ))≤((B/a)*(B/a+1):ℕ) := by exact_mod_cast hb
  omega

/-- All eligible sites inject into the interval of complementary weights. -/
theorem terminal_site_count (a B:ℕ) (ha:0<a) (hB:0<B)
    (C:Finset ℕ) (hC:∀ c∈C,0<c ∧ c∣B ∧ a≤c) :
    C.card≤B/a := by
  classical
  obtain ⟨hi,hbounds⟩:=terminal_weight_budget 1 0 a B ha hB C (by simpa using hC)
  have hsub:C.image (fun c=>B/c)⊆Finset.Icc 1 (B/a) := by
    intro d hd
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hd
    apply Finset.mem_Icc.mpr
    obtain ⟨h1,h2⟩:=hbounds c hc
    exact ⟨by omega,by simpa using h2⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi,Nat.card_Icc] at hh
  simpa using hh

/-- If the required integer residual is too large, no signed terminal site
correction can reach it. This uses only the endpoint and grid. -/
theorem terminal_signed_residual_impossible (a B:ℕ) (ha:0<a) (hB:0<B)
    (C:Finset ℕ) (hC:∀ c∈C,0<c ∧ c∣B ∧ a≤c)
    (s:ℕ→ℤ) (hs:∀ c∈C, |s c|≤1) (R:ℤ)
    (hR:((B/a)*(B/a+1):ℕ)<2*|R|) :
    (∑ c∈C,s c*((B/c:ℕ):ℤ))≠R := by
  intro he
  have hh:=terminal_signed_budget a B ha hB C hC s hs
  rw [he] at hh
  omega

#print axioms terminal_signed_budget
#print axioms terminal_site_count
#print axioms terminal_signed_residual_impossible
end Erdos287
