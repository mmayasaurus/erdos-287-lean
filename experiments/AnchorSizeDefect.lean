module
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- If a path of prescribed length differs from its extremizer at even
one index, its mass differs by at least the smallest reciprocal difference
between consecutive integers in the interval. -/
theorem anchor_size_min_defect (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b)
    (j : Fin (a::ys).length)
    (hj : (a::ys)[j.val] < sizeExtreme false a b (a::ys).length j.val) :
    sizeMinMass a b (a::ys).length + 1/((b:ℚ)*b) ≤ unitSum (a::ys) := by
  let xs := a::ys
  let n := xs.length
  let f := sizeExtreme false a b n
  have hl : xs[xs.length-1]'(by simp [xs])=b := (List.getElem_length_sub_one_eq_getLast (by simp [xs])).trans hm
  have hbnds (i : Fin n) : xs[i.val]≤f i.val ∧ f i.val≤b := by
    have h1 := gap_index_distance xs hg 0 i.val (by omega) i.isLt
    have h2 := gap_index_distance xs hg i.val (xs.length-1) (by dsimp [n] at *;omega) (by simp [xs])
    have h0 : xs[0]'(by simp [xs])=a := rfl
    rw [h0] at h1
    rw [hl] at h2
    dsimp [f,sizeExtreme,n]
    omega
  have hd (i : Fin n) : (0:ℚ)≤1/(xs[i.val]:ℚ)-1/(f i.val:ℚ) := by
    have hx : 0<xs[i.val] := hp _ (List.getElem_mem _)
    have hf : 0<f i.val := hx.trans_le (hbnds i).1
    have hle : (1:ℚ)/(f i.val:ℚ)≤1/(xs[i.val]:ℚ) := by
      apply (div_le_div_iff₀ (by exact_mod_cast hf) (by exact_mod_cast hx)).mpr
      simp only [one_mul]
      exact_mod_cast (hbnds i).1
    linarith
  have hstrict : (1:ℚ)/((b:ℚ)*b)≤1/(xs[j.val]:ℚ)-1/(f j.val:ℚ) := by
    have hx : 0<xs[j.val] := hp _ (List.getElem_mem _)
    have hlt : xs[j.val]<f j.val := hj
    have hf : 0<f j.val := hx.trans hlt
    have hfb := (hbnds j).2
    have hxb : xs[j.val]≤b := hlt.le.trans hfb
    have hb : 0<b := hx.trans_le hxb
    have hxq : (0:ℚ)<xs[j.val] := by exact_mod_cast hx
    have hfq : (0:ℚ)<f j.val := by exact_mod_cast hf
    have hbq : (0:ℚ)<b := by exact_mod_cast hb
    have hgap : (1:ℚ)≤(f j.val:ℚ)-(xs[j.val]:ℚ) := by
      have h : (xs[j.val]:ℚ)+1≤f j.val := by exact_mod_cast (show xs[j.val]+1≤f j.val by omega)
      linarith
    have hprod : (xs[j.val]:ℚ)*(f j.val:ℚ)≤(b:ℚ)*b := by
      exact mul_le_mul (by exact_mod_cast hxb) (by exact_mod_cast hfb) hfq.le hbq.le
    have hh : (1:ℚ)/(b*b)≤1/((xs[j.val]:ℚ)*(f j.val:ℚ)) := by
      apply (div_le_div_iff₀ (mul_pos hbq hbq) (mul_pos hxq hfq)).mpr
      simpa using hprod
    have he : (1:ℚ)/(xs[j.val]:ℚ)-1/(f j.val:ℚ)=((f j.val:ℚ)-(xs[j.val]:ℚ))/((xs[j.val]:ℚ)*(f j.val:ℚ)) := by
      field_simp <;> ring
    rw [he]
    exact hh.trans (div_le_div_of_nonneg_right hgap (mul_pos hxq hfq).le)
  have hs : (1:ℚ)/((b:ℚ)*b)≤∑ i : Fin n, (1/(xs[i.val]:ℚ)-1/(f i.val:ℚ)) :=
    hstrict.trans (Finset.single_le_sum (fun i _=>hd i) (Finset.mem_univ j))
  rw [Finset.sum_sub_distrib] at hs
  have hs1 : unitSum xs=∑ i : Fin n, (1:ℚ)/(xs[i.val]) := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
  have hs2 : sizeMinMass a b n=∑ i : Fin n, (1:ℚ)/(f i.val) := by
    unfold sizeMinMass
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  change sizeMinMass a b n+1/((b:ℚ)*b)≤unitSum xs
  rw [hs1,hs2]
  linarith
#print axioms anchor_size_min_defect
end Erdos287
