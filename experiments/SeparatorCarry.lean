module
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- An arbitrary finite family of pairwise coprime denominator grids
has a unique vector of residues for a prescribed cleared numerator. -/
theorem separator_grid_unique (P : Finset ℕ) (d a r : ℕ → ℕ) (N : ℕ)
    (hc : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (d i).Coprime (d j))
    (ha : ∀ i ∈ P, a i < d i) (hr : ∀ i ∈ P, r i < d i)
    (hres : ∀ i ∈ P,
      r i * (∏ j ∈ P.erase i, d j) ≡ N [MOD d i])
    (he : ∑ i ∈ P, a i * (∏ j ∈ P.erase i, d j) = N) :
    ∀ i ∈ P, a i = r i := by
  classical
  intro i hi
  let f j := a j * (∏ k ∈ P.erase j, d k)
  have hz : ∀ j ∈ P.erase i, f j ≡ 0 [MOD d i] := by
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have hm : i ∈ P.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj'.1,hi⟩
    have hd := Finset.dvd_prod_of_mem d hm
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
  have hs : ∑ j ∈ P.erase i, f j ≡ 0 [MOD d i] := Nat.ModEq.sum_zero hz
  have hN : (∑ j ∈ P.erase i, f j) + f i = N := by
    rw [Finset.sum_erase_add _ _ hi]
    exact he
  have hmod : N ≡ f i [MOD d i] := by
    rw [← hN]
    simpa using hs.add (Nat.ModEq.refl (f i))
  have hcp : (d i).Coprime (∏ j ∈ P.erase i, d j) := by
    apply Nat.Coprime.prod_right
    intro j hj
    exact hc i hi j (Finset.mem_erase.mp hj).2 (Ne.symm (Finset.mem_erase.mp hj).1)
  have h := hmod.symm.trans (hres i hi).symm
  exact (Nat.ModEq.cancel_right_of_coprime hcp h).eq_of_lt_of_lt (ha i hi) (hr i hi)

theorem separator_grid_carry_excludes (P : Finset ℕ) (d r a : ℕ → ℕ) (N : ℕ)
    (hc : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → (d i).Coprime (d j))
    (ha : ∀ i ∈ P, a i < d i) (hr : ∀ i ∈ P, r i < d i)
    (hres : ∀ i ∈ P, r i * (∏ j ∈ P.erase i, d j) ≡ N [MOD d i])
    (hcarry : ∑ i ∈ P, r i * (∏ j ∈ P.erase i, d j) ≠ N) :
    ∑ i ∈ P, a i * (∏ j ∈ P.erase i, d j) ≠ N := by
  intro he
  have hu := separator_grid_unique P d a r N hc ha hr hres he
  apply hcarry
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hu i hi]

/-- The three coprime grids 2,3,5 cannot sum to 29/30 with proper
nonnegative numerators. -/
theorem separator_thirty_fixture (a b c : ℕ)
    (ha : a < 2) (hb : b < 3) (hc : c < 5) :
    15*a+10*b+6*c ≠ 29 := by omega

#print axioms separator_grid_unique
#print axioms separator_grid_carry_excludes
#print axioms separator_thirty_fixture
end Erdos287
