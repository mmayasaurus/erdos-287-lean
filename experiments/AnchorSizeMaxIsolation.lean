module
public import AnchorSizeMaxDefect
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor_size_max_isolated (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) :
    unitSum (a::ys)=sizeMaxMass a b (a::ys).length ∨
      unitSum (a::ys)+1/((b:ℚ)*b)≤sizeMaxMass a b (a::ys).length := by
  let xs := a::ys
  let n := xs.length
  by_cases he : ∀ i : Fin n,xs[i.val]=sizeExtreme true a b n i.val
  · left
    change unitSum xs=sizeMaxMass a b n
    unfold unitSum sizeMaxMass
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
    apply anchor_size_max_defect a b ys ha hp hg hm j
    change sizeExtreme true a b n j.val < xs[j.val]
    dsimp [sizeExtreme] at hj ⊢
    omega


theorem anchor_size_5_14 (ys : List Nat) (h : Counterexample (5::ys))
    (hm : (5::ys).getLast (by simp)=14) : False := by
  have hp : ∀ d∈5::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hb : 14∈5::ys := hm ▸ List.getLast_mem (by simp)
  have hspan := gap_span_bound 5 ys h.2.2.1 14 hb
  have hlen : (5::ys).length≤10 := by
    have h1 := gap_index_distance (5::ys) h.2.2.1 0 ys.length (by omega) (by simp)
    have hh : (5::ys)[ys.length]'(by simp)=14 := by
      have hlast := List.getElem_length_sub_one_eq_getLast (l:=5::ys) (by simp)
      simpa using hlast.trans hm
    rw [hh] at h1
    simp at h1
    simp
    omega
  have ⟨hmin,hmax⟩ := anchor_size_mass_envelope 5 14 ys (by decide) hp h.2.2.1 hm
  have hn : (5::ys).length=8 := by
    have hcheck : ∀ n : Fin 11, 6≤n.val → sizeMinMass 5 14 n.val≤1 → 1≤sizeMaxMass 5 14 n.val → n.val=8 := by
      intro n
      fin_cases n <;> decide +kernel
    rw [he] at hmin hmax
    exact hcheck ⟨(5::ys).length,by omega⟩ (by simp;omega) hmin hmax
  have hh := anchor_size_max_isolated 5 14 ys (by decide) hp h.2.2.1 hm
  rw [hn,he] at hh
  exact (show ¬(1=sizeMaxMass 5 14 8 ∨ 1+1/((14:ℚ)*14)≤sizeMaxMass 5 14 8) by decide +kernel) hh
#print axioms anchor_size_max_isolated
#print axioms anchor_size_5_14
end Erdos287
