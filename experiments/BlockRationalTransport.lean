module
public import SplitDenominators
public import CoverLCM
public import CellHeightCore
public import Mathlib.Data.Rat.Lemmas
@[expose] public section
namespace Erdos287
/-- A list of rational block sums, without re-expanding their
denominators into the original unit fractions. -/
def blockRatSum : List Rat → Rat
  | [] => 0
  | a::as => a + blockRatSum as

theorem blockRatSum_den_dvd (L : List Rat) (D : ℕ) (hD : 0<D)
    (h : ∀ a∈L,a.den∣D) : (blockRatSum L).den∣D := by
  induction L with
  | nil => simp [blockRatSum]
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (a+blockRatSum L).den∣D
    exact dvd_trans (Rat.add_den_dvd_lcm _ _) (Nat.lcm_dvd ha ht)

theorem blockRatSum_lcm (L : List Rat) (h : 0 < listLCM (L.map Rat.den)) :
    (blockRatSum L).den ∣ listLCM (L.map Rat.den) :=
  blockRatSum_den_dvd L _ h (fun a ha =>
    dvd_listLCM _ _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

/-- Exact arithmetic across a partition: for a sum of rational
block values equal to 1, the reduced denominator of each block
must divide the LCM of the reduced denominations of all others. -/
theorem blockRat_transport (a : Rat) (L : List Rat)
    (h : blockRatSum (a::L)=1) :
    a.den ∣ listLCM (L.map Rat.den) := by
  have hL : 0 < listLCM (L.map Rat.den) := listLCM_pos _
    (fun x hx => by obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx; exact Nat.pos_of_ne_zero r.den_nz)
  have hs : a+blockRatSum L=1 := h
  rw [complementary_reduced_den a (blockRatSum L) hs]
  exact blockRatSum_lcm L hL

#print axioms blockRatSum_den_dvd
#print axioms blockRat_transport
end Erdos287

namespace Erdos287
/-- The necessary condition holds for any partition into blocks,
not only partitions whose first block is special. -/
theorem blockRatSum_append (A B : List Rat) :
    blockRatSum (A++B)=blockRatSum A+blockRatSum B := by
  induction A with
  | nil => simp [blockRatSum]
  | cons a A ih =>
    change a+blockRatSum (A++B)=a+blockRatSum A+blockRatSum B
    rw [ih,Rat.add_assoc]

theorem blockRat_transport_middle (a : Rat) (A B : List Rat)
    (h : blockRatSum (A++a::B)=1) :
    a.den∣listLCM ((A++B).map Rat.den) := by
  apply blockRat_transport a (A++B)
  rw [show blockRatSum (a::(A++B))=blockRatSum (A++a::B) by
    simp only [blockRatSum,blockRatSum_append]
    ac_rfl]
  exact h

theorem blockRatSum_flatten (X : List (List ℕ)) :
    blockRatSum (X.map unitSum)=unitSum X.flatten := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [List.map_cons,List.flatten_cons,blockRatSum,unitSum_append,ih]

theorem partition_reduced_transport (A B : List (List ℕ)) (xs : List ℕ)
    (h : unitSum (A++xs::B).flatten=1) :
    (unitSum xs).den∣listLCM ((A++B).map (fun s => (unitSum s).den)) := by
  have hh : blockRatSum (A.map unitSum++unitSum xs::B.map unitSum)=1 := by
    rw [← List.map_cons,← List.map_append,blockRatSum_flatten]
    exact h
  have ht := blockRat_transport_middle (unitSum xs) (A.map unitSum) (B.map unitSum) hh
  simpa only [← List.map_append,List.map_map,Function.comp_def] using ht

#print axioms blockRat_transport_middle
#print axioms partition_reduced_transport
end Erdos287
