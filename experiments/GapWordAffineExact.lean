import GapWordAffineComplete
open scoped BigOperators
namespace Erdos287

def fixedGapWord (U H : ℕ) (xs : List ℕ) : Prop :=
  xs.count 1=U ∧ xs.count 2=H ∧ ∀ n∈xs,n=1∨n=2

theorem fixed_gap_word_sum (U H : ℕ) (xs : List ℕ)
    (hx : fixedGapWord U H xs) : xs.sum=U+2*H := by
  obtain ⟨h1,h2,hmem⟩ := hx
  rw [←h1,←h2]
  clear h1 h2 U H
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (fun n hn=>hmem n (by simp [hn]))
    rcases hmem x (by simp) with rfl|rfl <;> simp [List.count_cons] at * <;> omega

theorem fixed_gap_word_perm (U H : ℕ) (xs ys : List ℕ)
    (hx : fixedGapWord U H xs) (hy : fixedGapWord U H ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro n
  by_cases h1 : n=1
  · subst n; rw [hx.1,hy.1]
  by_cases h2 : n=2
  · subst n; rw [hx.2.1,hy.2.1]
  have hx' : n∉xs := fun h=> (hx.2.2 n h).elim h1 h2
  have hy' : n∉ys := fun h=> (hy.2.2 n h).elim h1 h2
  simp [List.count_eq_zero.mpr hx',List.count_eq_zero.mpr hy']

/-- Exact characterization of all moduli of the fixed-count gap-word
mass family at any nontrivial surplus count with at least two unit
steps. In particular the admissible modulus family is independent
of U and H once the segment width is fixed. -/
theorem fixed_gap_word_modulus_iff (U H a : ℕ) (w : ℕ→ℤ) (g : ℤ)
    (hU : 2≤U) (hH : 1≤H) :
    (∀ xs ys, fixedGapWord U H xs → fixedGapWord U H ys →
      gapWordWeight w a xs ≡ gapWordWeight w a ys [ZMOD g]) ↔
    (∀ d, a+1≤d → d+1<a+U+2*H → w d ≡ w (d+1) [ZMOD g]) := by
  constructor
  · intro hh d hlo hhi
    obtain ⟨xs,ys,hx1,hx2,hy1,hy2,hxm,hym,he⟩ :=
      surplus_switch_realized U H a (d-a-1) hU hH (by omega) w
    have hm := hh xs ys ⟨hx1,hx2,hxm⟩ ⟨hy1,hy2,hym⟩
    rw [Int.modEq_iff_dvd] at hm ⊢
    have he' : gapWordWeight w a xs-gapWordWeight w a ys=w d-w (d+1) := by
      have hA : a+(d-a-1)+1=d := by omega
      have hB : a+(d-a-1)+2=d+1 := by omega
      simpa only [hA,hB] using he
    rw [←neg_sub,←he',neg_sub]
    exact hm
  · intro hs xs ys hx hy
    apply gap_word_perm_modEq w g a xs ys (fixed_gap_word_perm _ _ _ _ hx hy) hx.2.2
    rw [fixed_gap_word_sum _ _ _ hx]
    intro d hlo hhi
    exact hs d hlo (by omega)

#print axioms fixed_gap_word_modulus_iff
end Erdos287
