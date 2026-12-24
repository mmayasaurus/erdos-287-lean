module
public import AnchorSizePivot
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- If a path of prescribed length differs from its extremizer at even
one index, its mass differs by at least the smallest reciprocal difference
between consecutive integers in the interval. -/
theorem anchor_size_max_pivot_defect (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t≤ys.length) (hrel : b+t=a+2*ys.length)
    (hj : a+t < (a::ys)[t]'(by simp;omega)) :
    unitSum (a::ys)+1/(((a+t:Nat):ℚ)*((a+t+1:Nat):ℚ))≤sizeMaxMass a b (a::ys).length := by
  let j : Fin (a::ys).length := ⟨t,by simp;omega⟩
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
  have hstrict : (1:ℚ)/(((a+t:Nat):ℚ)*((a+t+1:Nat):ℚ))≤1/(f j.val:ℚ)-1/(xs[j.val]:ℚ) := by
    have hx : 0<xs[j.val] := hp _ (List.getElem_mem _)
    have hfval : f j.val=a+t := by dsimp [f,sizeExtreme,n,xs,j];omega
    have hlt : f j.val<xs[j.val] := by rw [hfval]; exact hj
    have hf : 0<f j.val := by dsimp [f,sizeExtreme];omega
    have hfq : (0:ℚ)<f j.val := by exact_mod_cast hf
    have hxq : (0:ℚ)<xs[j.val] := by exact_mod_cast hx
    have hge : (f j.val:ℚ)+1≤xs[j.val] := by exact_mod_cast (show f j.val+1≤xs[j.val] by omega)
    have hh : (1:ℚ)/(xs[j.val]:ℚ)≤1/((f j.val:ℚ)+1) := by
      apply (div_le_div_iff₀ hxq (by positivity)).mpr
      simpa using hge
    have he : (1:ℚ)/(f j.val:ℚ)-1/((f j.val:ℚ)+1)=1/((f j.val:ℚ)*((f j.val:ℚ)+1)) := by
      field_simp
      ring
    rw [hfval] at he hh
    push_cast
    push_cast at he hh
    rw [←he]
    rw [hfval]
    push_cast
    linarith
  have hs : (1:ℚ)/(((a+t:Nat):ℚ)*((a+t+1:Nat):ℚ))≤∑ i : Fin n, (1/(f i.val:ℚ)-1/(xs[i.val]:ℚ)) :=
    hstrict.trans (Finset.single_le_sum (fun i _=>hd i) (Finset.mem_univ j))
  rw [Finset.sum_sub_distrib] at hs
  have hs1 : unitSum xs=∑ i : Fin n, (1:ℚ)/(xs[i.val]) := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
  have hs2 : sizeMaxMass a b n=∑ i : Fin n, (1:ℚ)/(f i.val) := by
    unfold sizeMaxMass
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  change unitSum xs+1/(((a+t:Nat):ℚ)*((a+t+1:Nat):ℚ))≤sizeMaxMass a b n
  rw [hs1,hs2]
  linarith
#print axioms anchor_size_max_pivot_defect
end Erdos287
