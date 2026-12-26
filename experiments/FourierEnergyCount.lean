import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- If sum of centered-residue squares is bounded, at least half
    the sites have square at most twice the average upper bound. -/
theorem energy_half_small (S:Finset ℕ) (x:ℕ→ℝ) (E:ℝ)
    (hE:0≤E) (hne:S.Nonempty)
    (henergy:∑ n∈S,(x n)^2≤E) :
    S.card≤2*(S.filter (fun n=>(x n)^2≤2*E/S.card)).card := by
  classical
  let B := S.filter (fun n=>¬(x n)^2≤2*E/S.card)
  let C := S.filter (fun n=>(x n)^2≤2*E/S.card)
  have hsplit : C.card+B.card=S.card := S.card_filter_add_card_filter_not _
  change S.card≤2*C.card
  by_contra! h
  have hB : 0<B.card := by omega
  have hBn : B.Nonempty := Finset.card_pos.mp hB
  have hsum : ∑ n∈B,2*E/(S.card:ℝ)<∑ n∈B,(x n)^2 := by
    apply Finset.sum_lt_sum (fun n hn=>(lt_of_not_ge (Finset.mem_filter.mp hn).2).le)
    obtain ⟨n,hn⟩ := hBn
    exact ⟨n,hn,lt_of_not_ge (Finset.mem_filter.mp hn).2⟩
  have hBS : B⊆S := Finset.filter_subset _ _
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun n:ℕ=>(x n)^2) hBS (fun n _ _=>sq_nonneg (x n))
  have hs : (0:ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hb : (S.card:ℝ)≤2*(B.card:ℝ) := by exact_mod_cast (show S.card≤2*B.card by omega)
  have hE' : E≤(B.card:ℝ)*(2*E/S.card) := by
    have heq : (B.card:ℝ)*(2*E/S.card)=((B.card:ℝ)*2*E)/S.card := by ring
    rw [heq]
    apply (le_div_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_right hb hE]
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  linarith

/-- Only a bounded divisor multitude can realize small residue
    representatives in a single frequency. The exact map is
    j ↦ j*a_j; its integer values are restricted to an arithmetic
    progression with bounded length. -/
theorem inverse_frequency_divisor_bound (J:Finset ℕ) (u:ℕ→ℤ)
    (V:Finset ℤ) (R:ℕ)
    (hJ:∀ j∈J,0<j)
    (hV:∀ j∈J,(j:ℤ)*u j∈V)
    (hR:∀ v∈V,(J.filter (fun j : ℕ=>(j:ℤ)∣v)).card≤R) :
    J.card≤V.card*R := by
  classical
  have hs : J⊆V.biUnion (fun v=>J.filter (fun j : ℕ=>(j:ℤ)∣v)) := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨(j:ℤ)*u j,hV j hj,
      Finset.mem_filter.mpr ⟨hj,dvd_mul_right _ _⟩⟩
  calc
    _≤_ := Finset.card_le_card hs
    _≤∑ v∈V,(J.filter (fun j : ℕ=>(j:ℤ)∣v)).card := Finset.card_biUnion_le
    _≤∑ _v∈V,R := Finset.sum_le_sum hR
    _=_ := by simp

/-- Combine energy concentration and the divisor budget. This is
    the finite combinatorial step in the inverse-frequency proof;
    the existence of the low-energy frequency is a separate analytic
    statement proved through Fourier inversion. -/
theorem inverse_low_energy_count (J:Finset ℕ) (u:ℕ→ℤ) (E:ℝ)
    (V:Finset ℤ) (R:ℕ) (hE:0≤E) (hne:J.Nonempty)
    (henergy:∑ j∈J,(u j:ℝ)^2≤E)
    (hJ:∀ j∈J,0<j)
    (hV:∀ j∈J,(u j:ℝ)^2≤2*E/J.card→(j:ℤ)*u j∈V)
    (hR:∀ v∈V,(J.filter (fun j : ℕ=>(j:ℤ)∣v)).card≤R) :
    J.card≤2*V.card*R := by
  classical
  let C := J.filter (fun j=>(u j:ℝ)^2≤2*E/J.card)
  have hC : J.card≤2*C.card := energy_half_small J (fun j=>(u j:ℝ)) E hE hne henergy
  have hb := inverse_frequency_divisor_bound C u V R
    (fun j hj=>hJ j (Finset.mem_filter.mp hj).1)
    (fun j hj=>hV j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
    (fun v hv=>(Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hR v hv))
  exact hC.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hb)

#print axioms energy_half_small
#print axioms inverse_frequency_divisor_bound
#print axioms inverse_low_energy_count
end Erdos287
