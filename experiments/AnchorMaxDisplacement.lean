module
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- The total denominator displacement from the fixed-size maximum-mass extremizer is bounded by its missing reciprocal mass. -/
theorem anchor_max_displacement_budget (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) :
    unitSum (a::ys) + (∑ i : Fin (a::ys).length, ((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat):ℚ)/(((b-1:Nat):ℚ)*((b-2:Nat):ℚ)) ≤ sizeMaxMass a b (a::ys).length := by
  let xs := a::ys
  let n := xs.length
  let f := sizeExtreme true a b n
  have hl : xs[xs.length-1]'(by simp [xs])=b := (List.getElem_length_sub_one_eq_getLast (by simp [xs])).trans hm
  have hbnds (i : Fin n) : f i.val≤xs[i.val] ∧ xs[i.val]≤b := by
    have h1 := gap_index_distance xs hg 0 i.val (by omega) i.isLt
    have h2 := gap_index_distance xs hg i.val (xs.length-1) (by dsimp [n] at *;omega) (by simp [xs])
    have h0 : xs[0]'(by simp [xs])=a := rfl
    rw [h0] at h1
    rw [hl] at h2
    dsimp [f,sizeExtreme,n]
    omega
  let D : ℚ := ((b-1:Nat):ℚ)*((b-2:Nat):ℚ)
  have hd (i : Fin n) : ((xs[i.val]-f i.val:Nat):ℚ)/D≤1/(f i.val:ℚ)-1/(xs[i.val]:ℚ) := by
    have hx : 0<xs[i.val] := hp _ (List.getElem_mem _)
    have hf : 0<f i.val := by dsimp [f,sizeExtreme]; omega
    by_cases h : xs[i.val]=f i.val
    · rw [h,Nat.sub_self,Nat.cast_zero,zero_div,sub_self]
    · have hlt : f i.val<xs[i.val] := lt_of_le_of_ne (hbnds i).1 (Ne.symm h)
      have hlast : i.val ≠ n-1 := by
        intro hii
        apply h
        have hi0 : i.val=xs.length-1 := hii
        have hxi : xs[i.val]=b := by
          simp only [hi0]; exact hl
        have hf' : f i.val=b := by
          dsimp [f,sizeExtreme,n]
          rw [hi0]
          have h1 := gap_index_distance xs hg 0 (xs.length-1) (by omega) (by simp [xs])
          rw [hl] at h1
          have h0 : xs[0]'(by simp [xs])=a := rfl
          rw [h0] at h1
          omega
        omega
      have hxb : xs[i.val]≤b-1 := by
        have hh := gap_index_distance xs hg i.val (xs.length-1) (by dsimp [n] at *;omega) (by simp [xs])
        rw [hl] at hh
        omega
      have hfb : f i.val≤b-2 := by omega
      have h1 : 0<b-1 := hx.trans_le hxb
      have h2 : 0<b-2 := hf.trans_le hfb
      have hxq : (0:ℚ)<xs[i.val] := by exact_mod_cast hx
      have hfq : (0:ℚ)<f i.val := by exact_mod_cast hf
      have h1q : (0:ℚ)<((b-1:Nat):ℚ) := by exact_mod_cast h1
      have h2q : (0:ℚ)<((b-2:Nat):ℚ) := by exact_mod_cast h2
      have hD : 0<D := mul_pos h1q h2q
      have hprod : (xs[i.val]:ℚ)*(f i.val:ℚ)≤D := by
        dsimp [D]
        exact mul_le_mul (by exact_mod_cast hxb) (by exact_mod_cast hfb) hfq.le h1q.le
      have he : (1:ℚ)/(f i.val:ℚ)-1/(xs[i.val]:ℚ)=((xs[i.val]:ℚ)-(f i.val:ℚ))/((xs[i.val]:ℚ)*(f i.val:ℚ)) := by
        field_simp
      rw [he,Nat.cast_sub (hbnds i).1]
      apply (div_le_div_iff₀ hD (mul_pos hxq hfq)).mpr
      exact mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr (by exact_mod_cast (hbnds i).1))
  have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset (Fin n)))=>hd i)
  rw [←Finset.sum_div,Finset.sum_sub_distrib] at hs
  have hs1 : unitSum xs=∑ i : Fin n, (1:ℚ)/(xs[i.val]) := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
  have hs2 : sizeMaxMass a b n=∑ i : Fin n, (1:ℚ)/(f i.val) := by
    unfold sizeMaxMass
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  change unitSum xs+((∑ i : Fin n,(xs[i.val]-f i.val:Nat)):ℚ)/D≤sizeMaxMass a b n
  rw [hs1,hs2]
  linarith
#print axioms anchor_max_displacement_budget
end Erdos287


