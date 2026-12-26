import SecondLevelGridPeeling
import Mathlib.Algebra.GCDMonoid.Finset
open scoped BigOperators
namespace Erdos287

/-- A common integer grid for each summand is a grid for their sum. -/
theorem sum_den_dvd_common {I:Type*} (S:Finset I) (x:I→ℚ) (D:ℕ)
    (h:∀ i∈S,(x i).den∣D) :
    (∑ i∈S,x i).den∣D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))

/-- Exact row neutrality from the actual sum of all other rows.
    No assumption that their private grids are small is needed. -/
theorem shared_row_neutral {I:Type*} [DecidableEq I]
    (S:Finset I) (x:I→ℚ) (C:I→ℕ) (i:I) (t:ℚ) (B a k:ℕ)
    (hi:i∈S) (hs:∑ j∈S,x j=t)
    (hC:∀ j∈S,(x j).den∣C j) (ht:t.den∣B)
    (ha:0<a)
    (hgrid:0<Nat.gcd (C i) (Nat.lcm B ((S.erase i).lcm C)))
    (hm:|x i|≤(k:ℚ)/a)
    (hsmall:k*Nat.gcd (C i) (Nat.lcm B ((S.erase i).lcm C))<a) :
    x i=0 := by
  let y := ∑ j∈S.erase i,x j
  have he : x i+y=t := by
    dsimp [y]
    rw [Finset.add_sum_erase _ _ hi,hs]
  have hden : y.den∣(S.erase i).lcm C :=
    sum_den_dvd_common _ x _ (fun j hj=>(hC j (Finset.mem_of_mem_erase hj)).trans (Finset.dvd_lcm hj))
  exact shared_grid_forces_zero (x i) y t (C i) ((S.erase i).lcm C) B a k he
    (hC i hi) hden ht hgrid ha hm hsmall

/-- Iterated peeling certificate: every nonempty subfamily has a
    row forced to zero on its remaining shared grid. Then the entire
    residual target is zero. -/
theorem shared_grid_peeling {I:Type*} [DecidableEq I]
    (S:Finset I) (x:I→ℚ) (C k:I→ℕ) (a B:ℕ) (t:ℚ)
    (ha:0<a) (hs:∑ i∈S,x i=t) (ht:t.den∣B)
    (hC:∀ i∈S,(x i).den∣C i) (hm:∀ i∈S,|x i|≤(k i:ℚ)/a)
    (hpeel:∀ U⊆S,U.Nonempty→∃ i∈U,
      0<Nat.gcd (C i) (Nat.lcm B ((U.erase i).lcm C)) ∧
      k i*Nat.gcd (C i) (Nat.lcm B ((U.erase i).lcm C))<a) : t=0 := by
  have hproof : ∀ U⊆S,(∑ i∈U,x i)=t→t=0 := by
    intro U
    induction U using Finset.strongInductionOn
    rename_i U ih
    intro hU hsum
    by_cases he:U.Nonempty
    · obtain ⟨i,hi,hg,hsmall⟩ := hpeel U hU he
      have hz := shared_row_neutral U x C i t B a (k i) hi hsum
        (fun j hj=>hC j (hU hj)) ht ha hg (hm i (hU hi)) hsmall
      have hsum' : ∑ j∈U.erase i,x j=t := by
        have hh := Finset.add_sum_erase U x hi
        rw [hz,zero_add,hsum] at hh
        exact hh
      exact ih (U.erase i) (Finset.erase_ssubset hi) (Finset.erase_subset i U |>.trans hU) hsum'
    · have h : U=∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simpa [h] using hsum.symm
  exact hproof S (Finset.Subset.refl _) hs

#print axioms sum_den_dvd_common
#print axioms shared_row_neutral
#print axioms shared_grid_peeling
end Erdos287
