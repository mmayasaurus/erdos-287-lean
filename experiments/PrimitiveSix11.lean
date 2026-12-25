import PrimitiveTriplePacking
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
/-- A six-position primitive sequence in Z/11 cannot be partitioned
into two triples of distinct signed weights. -/
theorem primitive_six_two_triples_impossible (w : Fin 6→ZMod 11)
    (hzero : ∀ S : Finset (Fin 6),S.Nonempty → S≠Finset.univ → ∑ i∈S,w i≠0)
    (hd1 : w 0≠w 1 ∧ w 0≠w 2 ∧ w 1≠w 2)
    (hd2 : w 3≠w 4 ∧ w 3≠w 5 ∧ w 4≠w 5) : False := by
  have hsingle (i : Fin 6) : w i≠0 := by
    have h := hzero {i} (by simp) (by intro he; have hc := congrArg Finset.card he; simp at hc)
    simpa using h
  have hpair (i j : Fin 6) (hn : i≠j) : w i+w j≠0 := by
    have h := hzero {i,j} (by simp) (by intro he; have hc := congrArg Finset.card he; simp [hn] at hc)
    simpa [hn] using h
  have hodd : ∀ x : ZMod 11,x+x=0 → x=0 := by decide
  have ha := triple_inside_menu w ∅ 0 1 2 (by decide) (by decide) (by decide)
    (hsingle _) (hsingle _) (hsingle _) hd1.1 hd1.2.1 hd1.2.2
    (hpair _ _ (by decide)) (hpair _ _ (by decide)) (hpair _ _ (by decide)) hodd
  have hb := triple_inside_menu w {0,1,2} 3 4 5 (by decide) (by decide) (by decide)
    (hsingle _) (hsingle _) (hsingle _) hd2.1 hd2.2.1 hd2.2.2
    (hpair _ _ (by decide)) (hpair _ _ (by decide)) (hpair _ _ (by decide)) hodd
  have hd : Disjoint (translatedMenu w ∅ {0,1,2}) (translatedMenu w {0,1,2} {3,4,5}) :=
    translated_menu_disjoint w ∅ {0,1,2} {0,1,2} {3,4,5} (by decide) (by decide) (by decide) hzero
  have hc := Finset.card_le_univ ((translatedMenu w ∅ {0,1,2})∪(translatedMenu w {0,1,2} {3,4,5}))
  rw [Finset.card_union_of_disjoint hd,ZMod.card] at hc
  omega
#print axioms primitive_six_two_triples_impossible
