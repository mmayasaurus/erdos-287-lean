module
public import AnchorSizeDefect
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor_size_isolated (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) :
    unitSum (a::ys)=sizeMinMass a b (a::ys).length ∨
      sizeMinMass a b (a::ys).length+1/((b:ℚ)*b)≤unitSum (a::ys) := by
  let xs := a::ys
  let n := xs.length
  by_cases he : ∀ i : Fin n,xs[i.val]=sizeExtreme false a b n i.val
  · left
    change unitSum xs=sizeMinMass a b n
    unfold unitSum sizeMinMass
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i]
    rfl
  · right
    push Not at he
    obtain ⟨j,hj⟩ := he
    have h1 := gap_index_distance xs hg 0 j.val (by omega) j.isLt
    have h2 := gap_index_distance xs hg j.val (n-1) (by dsimp [n] at *;omega) (by dsimp [n,xs];simp)
    have h0 : xs[0]'(by simp [xs])=a := rfl
    have hl : xs[n-1]'(by dsimp [n,xs];simp)=b := (List.getElem_length_sub_one_eq_getLast (by simp [xs])).trans hm
    rw [h0] at h1
    rw [hl] at h2
    apply anchor_size_min_defect a b ys ha hp hg hm j
    change xs[j.val] < sizeExtreme false a b n j.val
    dsimp [sizeExtreme] at hj ⊢
    omega

theorem anchor_size_11_73 (ys : List Nat) (h : Counterexample (11::ys))
    (hm : (11::ys).getLast (by simp)=73) : False := by
  have hp : ∀ d∈11::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hb : 73∈11::ys := hm ▸ List.getLast_mem (by simp)
  have hspan := gap_span_bound 11 ys h.2.2.1 73 hb
  have hlen : (11::ys).length≤63 := by
    have h1 := gap_index_distance (11::ys) h.2.2.1 0 ys.length (by omega) (by simp)
    have hh : (11::ys)[ys.length]'(by simp)=73 := by
      have hlast := List.getElem_length_sub_one_eq_getLast (l:=11::ys) (by simp)
      simpa using hlast.trans hm
    rw [hh] at h1
    simp at h1
    simp
    omega
  have hmin := (anchor_size_mass_envelope 11 73 ys (by decide) hp h.2.2.1 hm).1
  have hn : (11::ys).length=32 := by
    have hcheck : ∀ n : Fin 64, 32≤n.val → sizeMinMass 11 73 n.val≤1 → n.val=32 := by
      intro n
      fin_cases n <;> decide +kernel
    rw [he] at hmin
    exact hcheck ⟨(11::ys).length,by omega⟩ (by simp;omega) hmin
  have hh := anchor_size_isolated 11 73 ys (by decide) hp h.2.2.1 hm
  rw [hn,he] at hh
  exact (show ¬(1=sizeMinMass 11 73 32 ∨ sizeMinMass 11 73 32+1/((73:ℚ)*73)≤1) by decide +kernel) hh
#print axioms anchor_size_isolated
#print axioms anchor_size_11_73
end Erdos287
