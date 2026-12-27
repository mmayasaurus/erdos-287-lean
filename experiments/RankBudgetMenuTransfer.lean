import RankBudgetFixture
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack

/-- A witness for one rank has a computable budget upper bound if
we provide a coordinatewise minimum vector for that rank.
This permits short certificates of rank exclusion. -/
theorem rank_budget_position_excluded (h:ℕ) (x g:Fin h→ℕ) (b:ℕ→ℤ)
    (hb:Antitone b) (hdom:∀ i,g i≤x i) (H:ℤ)
    (hH:H≤∑ i,b (x i)) (hs:∑ i,b (g i)<H) : False := by
  have hsum: (∑ i,b (x i))≤∑ i,b (g i):=Finset.sum_le_sum (fun i _=>hb (hdom i))
  omega

/-- Given a rank position, a certified greedy predecessor and
successor array bounds all other coordinates. Applying the
rank exclusion theorem does not enumerate any whole masks. -/
theorem rank_budget_split_bound (U:Finset ℕ) (h:ℕ) (x g:Fin h→ℕ)
    (i:Fin h) (d:ℕ) (b:ℕ→ℤ) (hb:Antitone b)
    (hx:pack U h x) (hi:x i=d)
    (hpre:∀ j, j < i →g j≤x j) (hmid:g i=d) (hpost:∀ j,i < j →g j≤x j)
    (H:ℤ) (hH:H≤∑ j,b (x j)) (hs:∑ j,b (g j)<H) : False := by
  apply rank_budget_position_excluded h x g b hb ?_ H hH hs
  intro j
  rcases lt_trichotomy j i with hh|hh|hh
  · exact hpre j hh
  · subst j; rw [hmid,hi]
  · exact hpost j hh

/-- Once rank menu membership is checked, their independent
congruences transfer directly to the exact sum. -/
theorem rank1168_verified_menus_exclude (x:Fin 19→ℕ)
    (hmem:∀ i:Fin 19,x i∈rank1168Menus[i.val]'(by simpa [rank1168Menus] using i.isLt))
    (hM:∑ i,((rank1168D/x i:ℕ):ℤ)=rank1168Target) : False := by
  classical
  let ref:Fin 19→ℕ:=fun i=>(rank1168Menus[i.val]'(by simpa [rank1168Menus] using i.isLt)).headD 1
  have href:∀ i:Fin 19,ref i∈rank1168Menus[i.val]'(by simpa [rank1168Menus] using i.isLt):=by decide +kernel
  have hsum:∑ i,((rank1168D/ref i:ℕ):ℤ)=rank1168Ref:=by decide +kernel
  have hh:rank1168G∣∑ i:Fin 19,(((rank1168D/x i:ℕ):ℤ)-((rank1168D/ref i:ℕ):ℤ)):=by
    apply Finset.dvd_sum
    intro i hi
    exact rank1168_menu_divisibility _ (List.getElem_mem (by simpa [rank1168Menus] using i.isLt)) _ (hmem i) _ (href i)
  rw [Finset.sum_sub_distrib,hM,hsum] at hh
  exact rank1168_strict_arithmetic.2.1 hh
#print axioms rank_budget_position_excluded
#print axioms rank_budget_split_bound
#print axioms rank1168_verified_menus_exclude
end Erdos287
