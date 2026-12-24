module
public import AnchorSizePivotDefect
public import AnchorSizeMaxPivotDefect
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor_size_min_pivot_isolated (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t≤ys.length) (hrel : b=a+ys.length+t) :
    unitSum (a::ys)=sizeMinMass a b (a::ys).length ∨
      sizeMinMass a b (a::ys).length+1/(((a+2*t:Nat):ℚ)*((a+2*t-1:Nat):ℚ))≤unitSum (a::ys) := by
  let xs := a::ys
  let n := xs.length
  by_cases he : (a::ys)[t]'(by simp;omega)=a+2*t
  · left
    change unitSum xs=sizeMinMass a b n
    unfold unitSum sizeMinMass
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [min_pivot_rigid a b ys hg hm t ht hrel he i]
    rfl
  · right
    have hh := small_gaps_index_bound a ys hg t (by simp;omega)
    exact anchor_size_min_pivot_defect a b ys ha hp hg hm t ht hrel (by omega)

theorem anchor_size_max_pivot_isolated (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t≤ys.length) (hrel : b+t=a+2*ys.length) :
    unitSum (a::ys)=sizeMaxMass a b (a::ys).length ∨
      unitSum (a::ys)+1/(((a+t:Nat):ℚ)*((a+t+1:Nat):ℚ))≤sizeMaxMass a b (a::ys).length := by
  let xs := a::ys
  let n := xs.length
  by_cases he : (a::ys)[t]'(by simp;omega)=a+t
  · left
    change unitSum xs=sizeMaxMass a b n
    unfold unitSum sizeMaxMass
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [max_pivot_rigid a b ys hg hm t ht hrel he i]
    rfl
  · right
    have hh := gap_index_distance (a::ys) hg 0 t (by omega) (by simp;omega)
    simp only [List.getElem_cons_zero] at hh
    exact anchor_size_max_pivot_defect a b ys ha hp hg hm t ht hrel (by omega)

theorem anchor_pivot_2_5 (ys : List Nat) (h : Counterexample (2::ys))
    (hm : (2::ys).getLast (by simp)=5) : False := by
  have hp : ∀ d∈2::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hb : 5∈2::ys := hm ▸ List.getLast_mem (by simp)
  have hspan := gap_span_bound 2 ys h.2.2.1 5 hb
  have hlen : ys.length≤3 := by
    have h1 := gap_index_distance (2::ys) h.2.2.1 0 ys.length (by omega) (by simp)
    have hh : (2::ys)[ys.length]'(by simp)=5 := by
      have hlast := List.getElem_length_sub_one_eq_getLast (l:=2::ys) (by simp)
      simpa using hlast.trans hm
    rw [hh] at h1
    simp at h1
    omega
  have hmin := (anchor_size_mass_envelope 2 5 ys (by decide) hp h.2.2.1 hm).1
  have hn : ys.length=2 := by
    have hcheck : ∀ n : Fin 5, 3≤n.val → sizeMinMass 2 5 n.val≤1 → n.val=3 := by
      intro n
      fin_cases n <;> decide +kernel
    rw [he] at hmin
    have := hcheck ⟨(2::ys).length,by simp;omega⟩ (by simp;omega) hmin
    simp at this
    omega
  have hh := anchor_size_min_pivot_isolated 2 5 ys (by decide) hp h.2.2.1 hm 1 (by omega) (by omega)
  simp only [List.length_cons,hn] at hh
  rw [he] at hh
  exact (show ¬(1=sizeMinMass 2 5 3 ∨ sizeMinMass 2 5 3+1/((4:ℚ)*3)≤1) by decide +kernel) hh
#print axioms anchor_size_min_pivot_isolated
#print axioms anchor_size_max_pivot_isolated
#print axioms anchor_pivot_2_5
end Erdos287
