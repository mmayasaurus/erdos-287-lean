module
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- If a path of prescribed length differs from its extremizer at even
one index, its mass differs by at least the smallest reciprocal difference
between consecutive integers in the interval. -/
theorem anchor_size_max_defect (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b)
    (j : Fin (a::ys).length)
    (hj : sizeExtreme true a b (a::ys).length j.val < (a::ys)[j.val]) :
    unitSum (a::ys)+1/((b:ℚ)*b)≤sizeMaxMass a b (a::ys).length := by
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
  have hd (i : Fin n) : (0:ℚ)≤1/(f i.val:ℚ)-1/(xs[i.val]:ℚ) := by
    have hx : 0<xs[i.val] := hp _ (List.getElem_mem _)
    have hf : 0<f i.val := by dsimp [f,sizeExtreme];omega
    have hle : (1:ℚ)/(xs[i.val]:ℚ)≤1/(f i.val:ℚ) := by
      apply (div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hf)).mpr
      simp only [one_mul]
      exact_mod_cast (hbnds i).1
    linarith
  have hstrict : (1:ℚ)/((b:ℚ)*b)≤1/(f j.val:ℚ)-1/(xs[j.val]:ℚ) := by
    have hx : 0<xs[j.val] := hp _ (List.getElem_mem _)
    have hlt : f j.val<xs[j.val] := hj
    have hf : 0<f j.val := by dsimp [f,sizeExtreme];omega
    have hxb := (hbnds j).2
    have hfb : f j.val≤b := hlt.le.trans hxb
    have hb : 0<b := hx.trans_le hxb
    have hxq : (0:ℚ)<xs[j.val] := by exact_mod_cast hx
    have hfq : (0:ℚ)<f j.val := by exact_mod_cast hf
    have hbq : (0:ℚ)<b := by exact_mod_cast hb
    have hgap : (1:ℚ)≤(xs[j.val]:ℚ)-(f j.val:ℚ) := by
      have h : (f j.val:ℚ)+1≤xs[j.val] := by exact_mod_cast (show f j.val+1≤xs[j.val] by omega)
      linarith
    have hprod : (xs[j.val]:ℚ)*(f j.val:ℚ)≤(b:ℚ)*b := by
      exact mul_le_mul (by exact_mod_cast hxb) (by exact_mod_cast hfb) hfq.le hbq.le
    have hh : (1:ℚ)/(b*b)≤1/((xs[j.val]:ℚ)*(f j.val:ℚ)) := by
      apply (div_le_div_iff₀ (mul_pos hbq hbq) (mul_pos hxq hfq)).mpr
      simpa using hprod
    have he : (1:ℚ)/(f j.val:ℚ)-1/(xs[j.val]:ℚ)=((xs[j.val]:ℚ)-(f j.val:ℚ))/((xs[j.val]:ℚ)*(f j.val:ℚ)) := by
      field_simp <;> ring
    rw [he]
    exact hh.trans (div_le_div_of_nonneg_right hgap (mul_pos hxq hfq).le)
  have hs : (1:ℚ)/((b:ℚ)*b)≤∑ i : Fin n, (1/(f i.val:ℚ)-1/(xs[i.val]:ℚ)) :=
    hstrict.trans (Finset.single_le_sum (fun i _=>hd i) (Finset.mem_univ j))
  rw [Finset.sum_sub_distrib] at hs
  have hs1 : unitSum xs=∑ i : Fin n, (1:ℚ)/(xs[i.val]) := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
  have hs2 : sizeMaxMass a b n=∑ i : Fin n, (1:ℚ)/(f i.val) := by
    unfold sizeMaxMass
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  change unitSum xs+1/((b:ℚ)*b)≤sizeMaxMass a b n
  rw [hs1,hs2]
  linarith
#print axioms anchor_size_max_defect
end Erdos287
