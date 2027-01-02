import CompactPengConcreteFortyGroups

/-! 145-group geometry at variable dimension, adapted from Xuyang Peng,
Groups.lean and ClassicalDI/Template145/Geometry.lean, pinned commit
5c8d4de04cfcc78f4fe458a526186930c3f3a6ef (Apache-2.0). -/
namespace Erdos287.CompactPole
/-- A set in `[0,N]` avoiding the differences `[a,b]` has at most `a` elements
when `N < a+b`. Translate its minimum to zero and fold the upper end down by `b`. -/
theorem card_le_of_avoids_differences (s : Finset ℕ) (a b N : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hN : N < a + b)
    (hbound : ∀ x ∈ s, x ≤ N)
    (havoid : ∀ x ∈ s, ∀ y ∈ s, a ≤ y - x → y - x ≤ b → False) :
    s.card ≤ a := by
  classical
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    have hmin : ∀ x ∈ s, m ≤ x := fun x hx => s.min'_le x hx
    let f : ℕ → ℕ := fun x => if x - m < a then x - m else x - m - b
    have hf : ∀ x ∈ s, f x < a := by
      intro x hx
      dsimp [f]
      split_ifs with h
      · exact h
      · have hxN := hbound x hx
        omega
    have hinj : Set.InjOn f (s : Set ℕ) := by
      intro x hx y hy heq
      have hmx := hmin x hx
      have hmy := hmin y hy
      have hxN := hbound x hx
      have hyN := hbound y hy
      have hdx : x - m < a ∨ b < x - m := by
        by_cases h : x - m < a
        · exact Or.inl h
        · exact Or.inr (by
            by_contra hn
            exact havoid m hm x hx (by omega) (by omega))
      have hdy : y - m < a ∨ b < y - m := by
        by_cases h : y - m < a
        · exact Or.inl h
        · exact Or.inr (by
            by_contra hn
            exact havoid m hm y hy (by omega) (by omega))
      dsimp [f] at heq
      split_ifs at heq with hxlo hylo
      · omega
      · have hdiff : y - x = b := by omega
        exact False.elim (havoid x hx y hy (by omega) (by omega))
      · have hdiff : x - y = b := by omega
        exact False.elim (havoid y hy x hx (by omega) (by omega))
      · omega
    calc
      s.card ≤ (Finset.range a).card :=
        Finset.card_le_card_of_injOn f (by simpa [Set.MapsTo] using hf) hinj
      _ = a := Finset.card_range a
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]


theorem compact_pair_in_forty_groups (s:Finset (Fin 145)) (hs:40≤s.card):
    ∃ i∈s,∃ j∈s,39≤j.val-i.val∧j.val-i.val≤106:=by
  classical
  by_contra h
  have hcard : (s.image Fin.val).card≤39:=by
    apply card_le_of_avoids_differences (s.image Fin.val) 39 106 144
    · norm_num
    · norm_num
    · norm_num
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      exact Nat.le_of_lt_succ i.isLt
    · intro x hx y hy hlo hhi
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
      exact h ⟨i,hi,j,hj,hlo,hhi⟩
  have he:(s.image Fin.val).card=s.card:=Finset.card_image_of_injective s Fin.val_injective
  omega

theorem compact_prime_groups_find_pair {k:ℕ} (A:Fin k→ℕ) (group:Fin k→Fin 145) (r:ℕ)
    (hgroup:Monotone group) (h:40≤(hitGroups (compactGroupedCount A group r)).card):
    ∃ i j:Fin k,i<j∧(A i*r+1).Prime∧(A j*r+1).Prime∧39≤(group j).val-(group i).val∧(group j).val-(group i).val≤106:=by
  obtain ⟨g,hg,g',hg',hlo,hhi⟩:=compact_pair_in_forty_groups _ h
  have hp(g:Fin 145)(hg:g∈hitGroups (compactGroupedCount A group r)):
      ∃ i:Fin k,group i=g∧(A i*r+1).Prime:=by
    have hpos:= (Finset.mem_filter.mp hg).2
    by_contra! H
    have hzero:compactGroupedCount A group r g=0:=by
      unfold compactGroupedCount
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (by intro hh; exact H i hh.1 hh.2)]
    linarith
  obtain ⟨i,hi,hpi⟩:=hp g hg
  obtain ⟨j,hj,hpj⟩:=hp g' hg'
  have hgg:g<g':=by change g.val<g'.val;omega
  have hij:i<j:=lt_of_not_ge (fun hji=>not_le_of_gt hgg (by simpa only [hi,hj] using hgroup hji))
  exact ⟨i,j,hij,hpi,hpj,by simpa only [hi,hj] using hlo,by simpa only [hi,hj] using hhi⟩
/-- The numerical window used for the consecutive omitted denominators. -/
theorem edge_window_of_scaled_bounds {S M d x a b z : ℝ}
    (hS : 0 < S) (hM : 100000 ≤ M)
    (hdlower : (389999 / 10000 : ℝ) * S ≤ d)
    (hdupper : d ≤ (1060001 / 10000 : ℝ) * S)
    (hxlower : (38997 / 1000 : ℝ) * S * M ≤ x)
    (hxupper : x ≤ (38999 / 1000 : ℝ) * S * M)
    (ha : 0 ≤ a) (hb : b ≤ (9 / 10000 : ℝ) * S * M)
    (hz : d * z = x + a) (hz1 : d * (z + 1) = x + b) :
    M / Real.exp 1 + 1 < z ∧ z + 1 ≤ M := by
  have hMpos : 0 < M := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hdlower
  have hzprod : 0 < d * z := by
    have : 0 < (38997 / 1000 : ℝ) * S * M := by positivity
    linarith
  have hzpos : 0 < z := (mul_pos_iff_of_pos_left hd).mp hzprod
  have hxz : (38997 / 1000 : ℝ) * M ≤ (1060001 / 10000 : ℝ) * z := by
    apply le_of_mul_le_mul_left (a := S) _ hS
    have := mul_le_mul_of_nonneg_right hdupper hzpos.le
    nlinarith
  have hzlower : (389970 / 1060001 : ℝ) * M ≤ z := by linarith
  have hexp : 1 / Real.exp 1 < (40320 / 109601 : ℝ) := by
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    nlinarith [Real.exp_one_gt_d9]
  have hrecip : M / Real.exp 1 ≤ (40320 / 109601 : ℝ) * M := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hexp.le hMpos.le
  constructor
  · have hmargin : (40320 / 109601 : ℝ) * M + 1 < (389970 / 1060001 : ℝ) * M := by
      linarith
    linarith
  · apply le_of_mul_le_mul_left (a := d) _ hd
    have hdm := mul_le_mul_of_nonneg_right hdlower hMpos.le
    linarith


#print axioms compact_pair_in_forty_groups
#print axioms compact_prime_groups_find_pair
#print axioms edge_window_of_scaled_bounds
end Erdos287.CompactPole
