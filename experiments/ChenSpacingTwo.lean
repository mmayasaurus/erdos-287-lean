module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- Pigeonholing by parity rather than modulo five: 125 distinct
bad exponents suffice to find 63 with separation at least two. -/
theorem spacing_two_selection (B : Finset ℕ) (hB : 125 ≤ B.card) :
    ∃ T : Finset ℕ, T ⊆ B ∧ 63 ≤ T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i < j → i+2 ≤ j := by
  classical
  let E := B.filter (fun t => t%2 = 0)
  let O := B.filter (fun t => t%2 = 1)
  have hu : E ∪ O = B := by
    ext t
    simp only [E,O,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      by_cases hp : t%2=0
      · exact Or.inl ⟨h,hp⟩
      · exact Or.inr ⟨h,by omega⟩
  have hcard : B.card ≤ E.card+O.card := by
    rw [←hu]
    exact Finset.card_union_le _ _
  by_cases he : 63 ≤ E.card
  · refine ⟨E,filter_subset _ _,he,?_⟩
    intro i hi j hj hij
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    omega
  · have ho : 63 ≤ O.card := by omega
    refine ⟨O,filter_subset _ _,ho,?_⟩
    intro i hi j hj hij
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    omega

/-- The revised geometric target works with q_i/q_j at most 1/4.
Here X normalizes the target scale, D is a scaled edge difference,
R the scaled sieve variable and c the small translation. -/
theorem spacing_two_ratio (q D R c X b : ℚ)
    (hq : 0 < q) (hX : 0 < X)
    (hDlo : (3/4)*q ≤ D) (hDhi : D ≤ (1000001/1000000)*q)
    (hRlo : (74/100)*X ≤ R)
    (hRhi : R ≤ (740074/1000000)*X)
    (hc : 0 ≤ c) (hchi : c ≤ X/10000)
    (hb : b*D=R+c) :
    (7399/10000)*(X/q) < b ∧ b < (987/1000)*(X/q) := by
  have hD : 0<D := by linarith
  have hbpos : 0<b := by
    by_contra hn
    have hh : b*D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hD.le
    linarith
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hDhi hbpos.le
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hq).mpr
    nlinarith
  · have hmul := mul_le_mul_of_nonneg_left hDlo hbpos.le
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hq).mpr
    nlinarith

/-- Rational interval geometry for every dyadic scale N≥100.
The lower comparison 2.71<e suffices for the entire block. -/
theorem spacing_two_block (N b : ℕ) (hN : 100 ≤ N)
    (hlo : (7399/10000 : ℚ)*(N:ℚ) < b)
    (hhi : (b:ℚ) < (987/1000 : ℚ)*N) :
    b+1 ≤ N ∧ (2*N:ℚ) < (271/100 : ℚ)*((b:ℚ)+1) := by
  have hn : (100:ℚ) ≤ N := by exact_mod_cast hN
  constructor
  · have h : (b:ℚ)+1 ≤ N := by linarith
    exact_mod_cast h
  · nlinarith

#print axioms spacing_two_selection
#print axioms spacing_two_ratio
#print axioms spacing_two_block
end Erdos287


namespace Erdos287
/-- Exact constants with the same geometric template and sieve
parameters, replacing the modulo-5 selection by modulo-2. -/
theorem spacing_two_constants :
    let G : ℕ := 9352984836830040
    let C : ℕ := 125*G
    C = 1169123104603755000 ∧
    2*C+1 = 2338246209207510001 ∧
    2*G*124+1 = 2319540239533849921 ∧
    20*(90997293124836+2*10^12) ≤ C/2-2 := by decide

#print axioms spacing_two_constants
end Erdos287

namespace Erdos287
/-- Any strictly increasing 63 real targets with consecutive
distances at least 1 have diameter at least 62. Thus scaling
the equispaced target cannot by itself compress its pair range. -/
theorem target_diameter (q : ℕ → ℚ)
    (h : ∀ i < 62, q i + 1 ≤ q (i+1)) :
    q 0 + 62 ≤ q 62 := by
  have aux : ∀ n : ℕ, n ≤ 62 → q 0 + (n:ℚ) ≤ q n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := h n (by omega)
      push_cast
      linarith
  exact aux 62 (by decide)

/-- With only the information that the normalized edge length
ranges from q/2 to q, no common normalization can place all
possible witnesses in the whole-dyadic-block coverage region.
This is an idealized bound ignoring rounding and perturbation. -/
theorem spacing_one_ideal_barrier (r e : ℚ) (he : 0<e) (he4 : e<4)
    (hlo : 2 ≤ e*r) (hhi : 2*r ≤ 1) : False := by
  have hr : 0<r := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt hn)
    linarith
  have h := mul_lt_mul_of_pos_right he4 hr
  linarith

#print axioms target_diameter
#print axioms spacing_one_ideal_barrier
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- The analytic input is explicitly isolated: if every
63-element spacing-two subset contains a good exponent,
at most 124 bad exponents occur in the window. -/
theorem spacing_two_bad_budget (U B : Finset ℕ) (hsub : B ⊆ U)
    (hsieve : ∀ T : Finset ℕ, T ⊆ U → T.card = 63 →
      (∀ i ∈ T, ∀ j ∈ T, i < j → i+2 ≤ j) →
      ∃ i ∈ T, i ∉ B) : B.card ≤ 124 := by
  by_contra H
  obtain ⟨T,hT,hcard,hsp⟩ := spacing_two_selection B (by omega)
  obtain ⟨A,hA,hAc⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨i,hi,hn⟩ := hsieve A (hA.trans (hT.trans hsub)) hAc
    (fun i hi j hj h => hsp i (hA hi) j (hA hj) h)
  exact hn (hT (hA hi))

#print axioms spacing_two_bad_budget
end Erdos287

namespace Erdos287
/-- Instead of spending half of the logarithmic budget on the
intercept, amortize the fixed intercept over the minimum
125-element moving window. -/
theorem amortized_geometric_window (u H : ℚ) (hH : 125 ≤ H)
    (hu : (4691371985314994:ℚ)*H ≤ u) :
    20*(233824620920751*H+90997293124836+2*10^12) ≤ u-2 := by
  nlinarith

#print axioms amortized_geometric_window
end Erdos287

namespace Erdos287
theorem amortized_geometric_constants :
    let G : ℕ := 4691371985314994
    let C : ℕ := 125*G
    C = 586421498164374250 ∧
    2*C+1 = 1172842996328748501 ∧
    2*G*124+1 = 1163460252358118513 ∧
    2*G*124+3 = 1163460252358118515 := by decide

#print axioms amortized_geometric_constants
end Erdos287
