module
public import AnchorDisplacementLocal
public import Window
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- A forbidden denominator far from the pivot excludes a small total displacement. -/
theorem forbidden_displacement (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b=a+ys.length+t)
    (K : Nat) (hK : (∑ i : Fin (a::ys).length, (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat))  ≤  K)
    (i : Fin (a::ys).length) (hfar : i.val+K ≤ t ∨ t+K ≤ i.val)
    (hforbid : sizeExtreme false a b (a::ys).length i.val ∉ a::ys) : False := by
  have hi := i.isLt
  have h1 := gap_index_distance (a::ys) hg 0 i.val (by omega) hi
  have h2 := gap_index_distance (a::ys) hg i.val ys.length (by simp at hi;omega) (by simp)
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have h := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using h.trans hm
  rw [hlast] at h2
  simp only [List.getElem_cons_zero] at h1
  have hdom : (a::ys)[i.val] ≤ sizeExtreme false a b (a::ys).length i.val := by
    simp [sizeExtreme]
    omega
  have hne : (a::ys)[i.val] ≠ sizeExtreme false a b (a::ys).length i.val := by
    intro h
    apply hforbid
    rw [←h]
    exact List.getElem_mem _
  have hlt := lt_of_le_of_ne hdom hne
  have hloc := displacement_local a b ys hg t ht hr K hK i hlt
  omega

theorem forbidden_displacement_17_60 (ys : List Nat)
    (h : Counterexample (17::ys)) (hm : (17::ys).getLast (by simp)=60)
    (hn : ys.length=36) : False := by
  have hp : ∀ d ∈ 17::ys, 0<d := fun d hd=>by have := h.2.1 d hd; omega
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  let k := ∑ i : Fin (17::ys).length, (sizeExtreme false 17 60 (17::ys).length i.val-(17::ys)[i.val]:Nat)
  have hbud := anchor_min_displacement_budget 17 60 ys (by decide) hp hg hm
  have hv : sizeMinMass 17 60 (17::ys).length=sizeMinMass 17 60 37 := by simp [hn]
  rw [←Nat.cast_sum] at hbud
  change sizeMinMass 17 60 (17::ys).length+(k:ℚ)/_  ≤  unitSum (17::ys) at hbud
  rw [hv,he] at hbud
  norm_num at hbud
  have hK : k ≤ 3 := by
    by_contra hh
    have hk' : (4:ℚ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have hnum : 1<sizeMinMass 17 60 37+(4:ℚ)/(59*58) := by decide +kernel
    linarith
  have hmax : ∀ d ∈ 17::ys, d<2*59^(0+1) := by
    intro d hd
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hd
    have hdist := gap_index_distance (17::ys) hg i ys.length (by simpa using hi) (by simp)
    have hlast : (17::ys)[ys.length]'(by simp)=60 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=17::ys) (by simp)
      simpa using hh.trans hm
    rw [hlast,heq] at hdist
    omega
  have ha := absent_of_bounded_multiples 59 0 1 1 (17::ys) (by decide)
    (by intro r hr hr1 hr2
        have hp59 : Nat.Prime 59 := by decide
        rcases (Nat.dvd_prime hp59).mp hr with h1|h2 <;> omega)
    (smallGaps_nodup _ hg) hp h.2.2.2 hmax (by decide) (by decide)
  have hf : 59 ∉ (17::ys) := fun hh=>ha 59 hh (by decide)
  let i : Fin (17::ys).length := ⟨35,by simp [hn]⟩
  have hi : sizeExtreme false 17 60 (17::ys).length i.val=59 := by simp [sizeExtreme,hn,i]
  exact forbidden_displacement 17 60 ys hg hm 7 (by omega) (by omega) 3 hK i (by right; change 7+3 ≤ 35; decide) (by rw [hi]; exact hf)
#print axioms forbidden_displacement
#print axioms forbidden_displacement_17_60
end Erdos287
