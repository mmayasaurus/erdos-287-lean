module
public import AnchorSizePivotIsolation
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Changing just the pivot by one unit makes the extremizer's
adjacent double/single steps into single/double steps, attaining the
exact lower runner-up increment. -/
theorem anchor_min_runner_pivot_attained (a b n t : Nat)
    (ha : 0<a) (ht : 0<t) (htn : t<n-1) (hrel : b=a+(n-1)+t) :
    ∃ ys : List Nat, (a::ys).length=n ∧ smallGaps (a::ys) ∧
      (a::ys).getLast (by simp)=b ∧ (∀ d∈a::ys,0<d) ∧
      unitSum (a::ys)=sizeMinMass a b n+1/(((a+2*t:Nat):ℚ)*((a+2*t-1:Nat):ℚ)) := by
  let f : Nat→Nat := sizeExtreme false a b n
  let g : Nat→Nat := fun i=>if i=t then f i-1 else f i
  let xs := (List.range n).map g
  have hn : 0<n := by omega
  have hlo : a+n-1≤b := by omega
  have hhi : b≤a+2*(n-1) := by omega
  have hl : xs.length=n := by simp [xs]
  have hget (i : Nat) (hi : i<xs.length) : xs[i]=g i := by simp [xs]
  have hg : smallGaps xs := by
    apply gaps_of_adjacent_indices
    intro i hi
    rw [hget i (by omega),hget (i+1) hi]
    dsimp [g,f,sizeExtreme]
    split <;> split <;> omega
  have hne : xs≠[] := by intro h; simp [h] at hl;omega
  have hhead : xs[0]'(by omega)=a := by
    rw [hget]
    dsimp [g,f]
    rw [if_neg (by omega)]
    exact size_extreme_first false a b n hn hlo hhi
  have hlast : xs.getLast hne=b := by
    rw [←List.getElem_length_sub_one_eq_getLast (by omega),hget,hl]
    dsimp [g,f]
    rw [if_neg (by omega)]
    exact size_extreme_last false a b n hn hlo hhi
  have hp : ∀ d∈xs,0<d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    rw [hget]
    dsimp [g,f,sizeExtreme]
    split <;> omega
  have hmass : unitSum xs=sizeMinMass a b n+1/(((a+2*t:Nat):ℚ)*((a+2*t-1:Nat):ℚ)) := by
    have h1 : unitSum xs=∑ i∈Finset.range n,(1:ℚ)/(g i) := by
      unfold xs unitSum
      simp [List.map_map,Function.comp_def]
      rfl
    have h2 : sizeMinMass a b n=∑ i∈Finset.range n,(1:ℚ)/(f i) := rfl
    rw [h1,h2]
    have hs : ∑ i∈Finset.range n,((1:ℚ)/(g i)-(1:ℚ)/(f i)) =
      (1:ℚ)/(g t)-(1:ℚ)/(f t) := by
      apply Finset.sum_eq_single t
      · intro i hi hit
        simp [g,hit]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [Finset.sum_sub_distrib] at hs
    have hft : f t=a+2*t := by dsimp [f,sizeExtreme];omega
    have hgt : g t=a+2*t-1 := by simp [g,hft]
    rw [hgt,hft] at hs
    have hq : (0:ℚ)<((a+2*t:Nat):ℚ) := by positivity
    have hq' : (0:ℚ)<((a+2*t-1:Nat):ℚ) := by exact_mod_cast (show 0<a+2*t-1 by omega)
    have he : (1:ℚ)/((a+2*t-1:Nat):ℚ)-1/((a+2*t:Nat):ℚ)=1/(((a+2*t:Nat):ℚ)*((a+2*t-1:Nat):ℚ)) := by
      field_simp
      push_cast [Nat.cast_sub (by omega : 1≤a+2*t)]
      ring
    linarith
  cases he : xs with
  | nil => contradiction
  | cons d ys =>
    have hd : d=a := by simpa [he] using hhead
    subst d
    exact ⟨ys,by simpa [he] using hl,by simpa [he] using hg,by simpa [he] using hlast,by simpa [he] using hp,by simpa [he] using hmass⟩
#print axioms anchor_min_runner_pivot_attained
end Erdos287
