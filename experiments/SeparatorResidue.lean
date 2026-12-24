module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- For two coprime rational grids, a specified total fixes
the contribution of either component modulo one. -/
theorem coprime_grid_unique (A B a b u v T : ℕ)
    (hc : A.Coprime B) (ha : a<A) (hu : u<A)
    (h1 : a*B+b*A=T) (h2 : u*B+v*A=T) : a=u := by
  have hmod : Nat.ModEq A (a*B) (u*B) := by
    change (a*B)%A=(u*B)%A
    have e : (a*B+b*A)%A=(u*B+v*A)%A := congrArg (· % A) (h1.trans h2.symm)
    simpa [Nat.add_mod, Nat.mul_mod] using e
  have h := Nat.ModEq.cancel_right_of_coprime hc hmod
  change a%A=u%A at h
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hu] at h

/-- A modular residue for the component can be determined in
advance, even without constructing a matching second component. -/
theorem coprime_grid_target (A B a b r T : ℕ)
    (hc : A.Coprime B) (ha : a<A) (hr : r<A)
    (h1 : a*B+b*A=T) (h2 : Nat.ModEq A (r*B) T) : a=r := by
  have hmod : Nat.ModEq A (a*B) T := by
    change (a*B)%A=T%A
    rw [←h1]
    simp [Nat.add_mod,Nat.mul_mod]
  have h := Nat.ModEq.cancel_right_of_coprime hc (hmod.trans h2.symm)
  change a%A=r%A at h
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hr] at h

#print axioms coprime_grid_unique
#print axioms coprime_grid_target
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- An exact total on a rational grid with a common divisor
still pins each component modulo the reduced modulus. -/
theorem noncoprime_grid_residue (A B a b u v T : ℕ) (hA : 0<A)
    (h1 : a*B+b*A=T) (h2 : u*B+v*A=T) :
    Nat.ModEq (A / A.gcd B) a u := by
  have hmod : Nat.ModEq A (a*B) (u*B) := by
    change (a*B)%A=(u*B)%A
    have e : (a*B+b*A)%A=(u*B+v*A)%A := congrArg (· % A) (h1.trans h2.symm)
    simpa [Nat.add_mod, Nat.mul_mod] using e
  exact Nat.ModEq.cancel_right_div_gcd hA hmod

#print axioms noncoprime_grid_residue
end Erdos287

namespace Erdos287
/-- On a rational grid with overlapping denominators, a short
numerator interval still makes the contribution unique. -/
theorem short_grid_unique (A B a b u v T lo hi : ℕ)
    (hA : 0<A) (h1 : a*B+b*A=T) (h2 : u*B+v*A=T)
    (ha : lo≤a ∧ a≤hi) (hu : lo≤u ∧ u≤hi)
    (hw : hi-lo<A/A.gcd B) : a=u := by
  have hm := noncoprime_grid_residue A B a b u v T hA h1 h2
  have hmod := Nat.ModEq.sub ha.1 hu.1 hm (Nat.ModEq.refl lo)
  change (a-lo)%(A/A.gcd B)=(u-lo)%(A/A.gcd B) at hmod
  rw [Nat.mod_eq_of_lt (by omega : a-lo<A/A.gcd B),
      Nat.mod_eq_of_lt (by omega : u-lo<A/A.gcd B)] at hmod
  omega

#print axioms short_grid_unique
end Erdos287

namespace Erdos287
/-- For the overlapping grids, a single residue certificate
rules out every possible contribution in a specified slice. -/
theorem grid_slice_exclusion (A B a b r T lo hi : ℕ)
    (hA : 0<A) (h1 : a*B+b*A=T)
    (hr : Nat.ModEq A (r*B) T)
    (ha : lo≤a ∧ a≤hi)
    (hcheck : ∀ x∈Finset.Icc lo hi, ¬ Nat.ModEq (A/A.gcd B) x r) : False := by
  have hm : Nat.ModEq A (a*B) T := by
    change (a*B)%A=T%A
    rw [←h1]
    simp [Nat.add_mod,Nat.mul_mod]
  have h := Nat.ModEq.cancel_right_div_gcd hA (hm.trans hr.symm)
  exact hcheck a (Finset.mem_Icc.mpr ha) h

theorem grid_fixture_18 (a b : ℕ)
    (he : a*1008+b*36465=19151418)
    (hI : 9052≤a ∧ a≤10696) : False := by
  apply grid_slice_exclusion 36465 1008 a b 2431 19151418 9052 10696
    (by decide) he (by decide) hI
  intro x hx
  have h := Finset.mem_Icc.mp hx
  change ¬x%12155=2431
  rw [Nat.mod_eq_of_lt (by omega : x<12155)]
  omega

#print axioms grid_slice_exclusion
#print axioms grid_fixture_18
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- Applying the grid exclusion to an actual unit-fraction
tail after [7,8,9,10]. The endpoint 18 must be present.
The partition uses odd and even future denominators. -/
theorem prefix_78910_no_18 (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 11 18) (hM : 18∈S)
    (hs : (∑ d ∈ S, (1:ℚ)/d) = 1313/2520) : False := by
  let X := S.filter (fun d => d%2=1)
  let Y := S.filter (fun d => d%2=0)
  have hXu : X ⊆ ({11,13,15,17} : Finset ℕ) := by
    intro d hd
    have h := Finset.mem_filter.mp hd
    have hr := Finset.mem_Icc.mp (hS h.1)
    have hl := hr.1
    have hh := hr.2
    interval_cases d <;> simp_all
  have hYu : Y ⊆ ({12,14,16,18} : Finset ℕ) := by
    intro d hd
    have h := Finset.mem_filter.mp hd
    have hr := Finset.mem_Icc.mp (hS h.1)
    have hl := hr.1
    have hh := hr.2
    interval_cases d <;> simp_all
  let a := ∑ d ∈ X, 36465/d
  let b := ∑ d ∈ Y, 1008/d
  have hXsum : (a:ℚ) = 36465 * ∑ d ∈ X, (1:ℚ)/d := by
    simp only [a,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have h := hXu hd
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  have hYsum : (b:ℚ) = 1008 * ∑ d ∈ Y, (1:ℚ)/d := by
    simp only [b,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have h := hYu hd
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  have hd : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro d hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    omega
  have hu : X∪Y=S := by
    ext d
    simp only [X,Y,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      by_cases he : d%2=0
      · exact Or.inr ⟨h,he⟩
      · exact Or.inl ⟨h,by omega⟩
  have htotal : (∑ d ∈ X, (1:ℚ)/d)+(∑ d ∈ Y, (1:ℚ)/d)=1313/2520 := by
    rw [←Finset.sum_union hd,hu,hs]
  have he : a*1008+b*36465=19151418 := by
    exact_mod_cast (show (a:ℚ)*1008+(b:ℚ)*36465=19151418 by linarith)
  have hble : b≤280 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg hYu (fun i hi hn => Nat.zero_le (1008/i))
    norm_num at h
    exact h.trans (by decide)
  have hbmin : 56≤b := by
    have h : 18∈Y := Finset.mem_filter.mpr ⟨hM,by decide⟩
    have h' := Finset.single_le_sum (f:=fun d : ℕ=>1008/d) (fun i hi=>Nat.zero_le _) h
    norm_num at h'
    exact h'
  have hale : a≤10696 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg hXu (fun i hi hn => Nat.zero_le (36465/i))
    norm_num at h
    exact h
  have halo : 9052≤a := by omega
  exact grid_fixture_18 a b he ⟨halo,hale⟩

#print axioms prefix_78910_no_18
end Erdos287
