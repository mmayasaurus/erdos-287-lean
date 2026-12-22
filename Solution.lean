module

public import CompleteThrough81
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

open scoped BigOperators

namespace PalomarErdos287

theorem erdos287_window81
    (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (hfirst : 1 < s ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk⟩)
    (hbound : ∀ i, s i ≤ 1358 * ((4 * 4756763419 ^ 115) / 500))
    (hsum : (∑ i, 1 / (s i : ℝ)) = 1) :
    3 ≤ @Finset.sup ℕ (Fin (k - 1))
      (Lattice.toSemilatticeSup (self := DistribLattice.toLattice (self := instDistribLatticeNat)))
      Nat.instOrderBot Finset.univ (fun i : Fin (k - 1) =>
      s ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩ -
      s ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le k 1)⟩) := by
  let xs := List.ofFn s
  have hlen' : xs.length = k := List.length_ofFn
  have hlen : 2 ≤ xs.length := by omega
  have ho : xs.Pairwise (· < ·) := List.pairwise_ofFn.mpr hmono
  have hpos : ∀ d ∈ xs, 1 < d := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact lt_of_lt_of_le hfirst (hmono.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i from Nat.zero_le _))
  have hsumQ : (∑ i : Fin k, 1 / (s i : ℚ)) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hsum
  have he : Erdos287.unitSum xs = 1 := by
    simpa [Erdos287.unitSum, xs, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hsumQ
  cases hm : xs.max? with
  | none =>
    have hnil := List.max?_eq_none_iff.mp hm
    simp [hnil] at hlen
  | some M =>
    have hhi : M ≤ Erdos287.pow81U := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.max?_eq_some_iff.mp hm).1
      exact hbound i
    obtain ⟨pre, post, a, b, hab, hgap⟩ :=
      Erdos287.gap_at_least_three_through_81 xs M hm hhi hlen ho hpos he
    have hpre : pre.length + 1 < k := by
      rw [hab] at hlen'
      simp at hlen'
      omega
    let i : Fin (k - 1) := ⟨pre.length, by omega⟩
    have ha : s ⟨pre.length, by omega⟩ = a := by
      calc
        s ⟨pre.length, by omega⟩ = xs[pre.length]'(by omega) :=
          (List.getElem_ofFn (by simpa [List.length_ofFn] using (show pre.length < k by omega))).symm
        _ = a := by
          simp [hab, List.getElem_append_right (Nat.le_refl _)]
    have hb : s ⟨pre.length + 1, by omega⟩ = b := by
      calc
        s ⟨pre.length + 1, by omega⟩ = xs[pre.length + 1]'(by omega) :=
          (List.getElem_ofFn (by simpa [List.length_ofFn] using hpre)).symm
        _ = b := by
          rw [show xs[pre.length + 1]'(by omega) =
            (pre ++ a :: b :: post)[pre.length + 1]'(by simp) by
              congr]
          simp [List.getElem_append_right (by omega : pre.length ≤ pre.length + 1)]
    refine le_trans ?_ (Finset.le_sup (b := i) (Finset.mem_univ i))
    change 3 ≤ s ⟨pre.length + 1, _⟩ - s ⟨pre.length, _⟩
    rw [ha, hb]
    omega

#print axioms erdos287_window81

end PalomarErdos287
