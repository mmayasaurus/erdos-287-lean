module
public import AnchorDisplacementLocal
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem displacement_mass_band (a b : Nat) (ys : List Nat)
    (hp : ∀ d  ∈  a::ys, 0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b=a+ys.length+t)
    (K : Nat) (hK : (∑ i : Fin (a::ys).length, (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)) = K)
    (L U : Nat) (hL : 0<L) (hU : 0<U)
    (hl : L+2*K ≤ a+2*t+1) (hu : a+2*t+K ≤ U+1) :
    sizeMinMass a b (a::ys).length+(K:ℚ)/((U:ℚ)*((U-1:Nat):ℚ))  ≤  unitSum (a::ys) ∧
    unitSum (a::ys)  ≤  sizeMinMass a b (a::ys).length+(K:ℚ)/((L:ℚ)*((L+1:Nat):ℚ)) := by
  let xs := a::ys
  let f := sizeExtreme false a b xs.length
  let D : Fin xs.length → Nat := fun i => f i.val-xs[i.val]
  have hsum : (∑ i, D i)=K := hK
  have hlast : xs[ys.length]'(by simp [xs])=b := by
    have h := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa [xs] using h.trans hm
  have hdom (i : Fin xs.length) : xs[i.val] ≤ f i.val := by
    have hi := i.isLt
    have h1 := gap_index_distance xs hg 0 i.val (by omega) hi
    have h2 := gap_index_distance xs hg i.val ys.length (by simp [xs] at hi;omega) (by simp [xs])
    rw [hlast] at h2
    have h0 : xs[0]'(by simp [xs])=a := rfl
    rw [h0] at h1
    change xs[i.val] ≤ min (a+2*i.val) (b-(ys.length-i.val))
    simp only [xs,List.length_cons] at hi
    omega
  have hband (i : Fin xs.length) (hi : 0<D i) : L ≤ xs[i.val] ∧ f i.val ≤ U := by
    have hi' : xs[i.val]<f i.val := by dsimp [D] at hi;omega
    have hloc := displacement_local a b ys hg t ht hr K hK.le i hi'
    change t+D i ≤ i.val+K ∧ i.val+D i ≤ t+K at hloc
    have hd : D i+xs[i.val]=f i.val := Nat.sub_add_cancel (hdom i)
    have hf : f i.val=min (a+2*i.val) (b-(ys.length-i.val)) := by rfl
    have hilen := i.isLt
    simp only [xs,List.length_cons] at hilen
    omega
  have hterms (i : Fin xs.length) :
      (D i:ℚ)/((U:ℚ)*((U-1:Nat):ℚ))  ≤  1/(xs[i.val]:ℚ)-1/(f i.val:ℚ) ∧
      1/(xs[i.val]:ℚ)-1/(f i.val:ℚ)  ≤  (D i:ℚ)/((L:ℚ)*((L+1:Nat):ℚ)) := by
    have hx : 0<xs[i.val] := hp _ (List.getElem_mem _)
    have hf : 0<f i.val := hx.trans_le (hdom i)
    by_cases h : D i=0
    · have h' : f i.val=xs[i.val] := by have hh : f i.val-xs[i.val]=0 := h; have := hdom i; omega
      simp [h,h']
    · have hpos : 0<D i := Nat.pos_of_ne_zero h
      obtain ⟨hlower,hupper⟩ := hband i hpos
      have hd : D i+xs[i.val]=f i.val := Nat.sub_add_cancel (hdom i)
      have hUL : 0<U-1 := by omega
      have hxq : (0:ℚ)<xs[i.val] := by exact_mod_cast hx
      have hfq : (0:ℚ)<f i.val := by exact_mod_cast hf
      have hUq : (0:ℚ)<U := by exact_mod_cast hU
      have hULq : (0:ℚ)<((U-1:Nat):ℚ) := by exact_mod_cast hUL
      have hLq : (0:ℚ)<L := by exact_mod_cast hL
      have hLsq : (0:ℚ)<((L+1:Nat):ℚ) := by positivity
      have hdq : (D i:ℚ)=(f i.val:ℚ)-(xs[i.val]:ℚ) := by
        change ((f i.val-xs[i.val]:Nat):ℚ)=_
        rw [Nat.cast_sub (hdom i)]
      have he : (1:ℚ)/(xs[i.val]:ℚ)-1/(f i.val:ℚ)=(D i:ℚ)/((xs[i.val]:ℚ)*(f i.val:ℚ)) := by rw [hdq];field_simp
      rw [he]
      constructor
      · apply div_le_div_of_nonneg_left (by positivity) (mul_pos hxq hfq)
        rw [mul_comm (xs[i.val]:ℚ)]
        exact mul_le_mul (by exact_mod_cast hupper) (by exact_mod_cast (show xs[i.val] ≤ U-1 by omega)) hxq.le hUq.le
      · apply div_le_div_of_nonneg_left (by positivity) (mul_pos hLq hLsq)
        exact mul_le_mul (by exact_mod_cast hlower) (by exact_mod_cast (show L+1 ≤ f i.val by omega)) hLsq.le hxq.le
  have h1 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ:Finset (Fin xs.length)))=>(hterms i).1)
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ:Finset (Fin xs.length)))=>(hterms i).2)
  rw [←Finset.sum_div,Finset.sum_sub_distrib,←Nat.cast_sum,hsum] at h1
  rw [←Finset.sum_div,Finset.sum_sub_distrib,←Nat.cast_sum,hsum] at h2
  have hs1 : unitSum xs=∑ i : Fin xs.length, (1:ℚ)/(xs[i.val]) := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
  have hs2 : sizeMinMass a b xs.length=∑ i : Fin xs.length, (1:ℚ)/(f i.val) := by
    unfold sizeMinMass
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  change sizeMinMass a b xs.length+_ ≤ unitSum xs ∧ unitSum xs ≤ sizeMinMass a b xs.length+_
  rw [hs1,hs2]
  constructor <;> linarith
#print axioms displacement_mass_band
end Erdos287
