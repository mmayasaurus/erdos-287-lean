module
public import AnchorSuffixBudget
public import Window
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem forbidden_suffix_12_50 (ys : List Nat)
    (h : Counterexample (12::ys)) (hm : (12::ys).getLast (by simp)=50)
    (hn : ys.length=28) : False := by
  have hp : ∀ d ∈ 12::ys, 0<d := fun d hd=>by have := h.2.1 d hd; omega
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  let k := ∑ i : Fin (12::ys).length, (sizeExtreme false 12 50 (12::ys).length i.val-(12::ys)[i.val]:Nat)
  have hbud := anchor_min_displacement_budget 12 50 ys (by decide) hp hg hm
  have hv : sizeMinMass 12 50 (12::ys).length=sizeMinMass 12 50 29 := by simp [hn]
  rw [←Nat.cast_sum] at hbud
  change sizeMinMass 12 50 (12::ys).length+(k:ℚ)/_  ≤  unitSum (12::ys) at hbud
  rw [hv,he] at hbud
  norm_num at hbud
  have hK : k ≤ 24 := by
    by_contra hh
    have hk' : (25:ℚ) ≤ k := by exact_mod_cast (show 25 ≤ k by omega)
    have hnum : 1<sizeMinMass 12 50 29+(25:ℚ)/(49*48) := by decide +kernel
    linarith
  have hmax : ∀ d ∈ 12::ys, d ≤ 50 := by
    intro d hd
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hd
    have hdist := gap_index_distance (12::ys) hg i ys.length (by simpa using hi) (by simp)
    have hlast : (12::ys)[ys.length]'(by simp)=50 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=12::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast,heq] at hdist
    omega
  have hforbid (p : Nat) (hpr : p.Prime) (hbig : 25<p) : p∉12::ys := by
    have ha := absent_of_bounded_multiples p 0 1 1 (12::ys) hpr.one_lt
      (by intro r hr hr1 hr2; rcases (Nat.dvd_prime hpr).mp hr with he|he <;> omega)
      (smallGaps_nodup _ hg) hp h.2.2.2
      (by intro d hd; have := hmax d hd; simp;omega) (by decide) (by simp; omega)
    intro hm
    exact ha p hm (by simp)
  let J : Finset (Fin (12::ys).length) :=
    Finset.Icc ⟨10,by simp [hn]⟩ ⟨18,by simp [hn]⟩
  let O : Finset Nat := {41,43,47}
  have hj : ∀ i ∈ J, 10 ≤ i.val := by
    intro i hi
    exact (Finset.mem_Icc.mp hi).1
  have ho : ∀ i ∈ J, ∀ d∈O,
      sizeExtreme false 12 50 (12::ys).length i.val < d ∧ d ≤ 50 ∧ d∉12::ys := by
    intro i hi d hd
    have hh := (Finset.mem_Icc.mp hi).2
    change i.val ≤ 18 at hh
    have hh2 : sizeExtreme false 12 50 (12::ys).length i.val  ≤ 40 := by
      simp [sizeExtreme,hn]; omega
    simp [O] at hd
    rcases hd with rfl|rfl|rfl
    all_goals exact ⟨by omega,by decide,hforbid _ (by decide) (by decide)⟩
  have hb := suffix_forbidden_budget 12 50 ys hg hm 10 (by omega) (by omega) J O hj ho
  have hJcard : J.card=9 := by dsimp [J]; rw [Fin.card_Icc]; rfl
  have hOcard : O.card=3 := by decide
  rw [hJcard,hOcard] at hb
  change 9*3 ≤ k at hb
  omega
#print axioms forbidden_suffix_12_50
end Erdos287
