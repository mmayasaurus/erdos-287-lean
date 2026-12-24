module
public import AnchorOppositeOmissions
public import Window
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem opposite_blocks_18_118 (ys : List Nat)
    (h : Counterexample (18::ys)) (hm : (18::ys).getLast (by simp)=118)
    (hn : ys.length=53) : False := by
  have hp : ∀ d  ∈  18::ys,0<d := fun d hd=>by have := h.2.1 d hd; omega
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  let k := ∑ i : Fin (18::ys).length, (sizeExtreme false 18 118 (18::ys).length i.val-(18::ys)[i.val]:Nat)
  have hbud := anchor_min_displacement_budget 18 118 ys (by decide) hp hg hm
  have hv : sizeMinMass 18 118 (18::ys).length=sizeMinMass 18 118 54 := by simp [hn]
  rw [←Nat.cast_sum] at hbud
  change sizeMinMass 18 118 (18::ys).length+(k:ℚ)/_  ≤  unitSum (18::ys) at hbud
  rw [hv,he] at hbud
  norm_num at hbud
  have hK : k ≤ 16 := by
    by_contra hh
    have hh' : (17:ℚ) ≤ k := by exact_mod_cast (show 17 ≤ k by omega)
    have hnum : 1<sizeMinMass 18 118 54+(17:ℚ)/(117*116) := by decide +kernel
    linarith
  have hmax : ∀ d  ∈  18::ys,d ≤ 118 := by
    intro d hd
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hd
    have hdist := gap_index_distance (18::ys) hg i ys.length (by simpa using hi) (by simp)
    have hh : (18::ys)[ys.length]'(by simp)=118 := by
      have hh := List.getElem_length_sub_one_eq_getLast (l:=18::ys) (by simp)
      simpa using hh.trans hm
    rw [hh,heq] at hdist
    omega
  have hf (p c : Nat) (hpr : p.Prime) (hc : c ∈ List.range' 1 2) (hbig : 118<3*p) (hp3 : 3<p) : p*c∉18::ys := by
    have ha := absent_of_bounded_multiples p 0 2 2 (18::ys) hpr.one_lt
      (by intro r hr hr1 hr2; rcases (Nat.dvd_prime hpr).mp hr with e|e <;> omega)
      (smallGaps_nodup _ hg) hp h.2.2.2
      (by intro d hd; have := hmax d hd; simp;omega) (by decide) (by change 3<p; exact hp3)
    intro hh
    exact ha _ hh (by simp)
  have h61 : 61∉18::ys := by simpa using hf 61 1 (by decide) (by decide) (by decide) (by decide)
  have h82 : 82∉18::ys := hf 41 2 (by decide) (by decide) (by decide) (by decide)
  have h83 : 83∉18::ys := by simpa using hf 83 1 (by decide) (by decide) (by decide) (by decide)
  have h86 : 86∉18::ys := hf 43 2 (by decide) (by decide) (by decide) (by decide)
  have hlast : (18::ys)[ys.length]'(by simp)=118 := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=18::ys) (by simp)
    simpa using hh.trans hm
  have hdist := gap_index_distance (18::ys) hg 38 ys.length (by omega) (by simp)
  rw [hlast] at hdist
  have hlow : 86<(18::ys)[38]'(by simp;omega) := by omega
  let S : Finset (Nat×Nat) := {(61,82),(83,86)}
  have hs : ∀ u  ∈  S, 18<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧
      u.2<(18::ys)[38]'(by simp;omega) ∧ u.1∉18::ys ∧ u.2∉18::ys := by
    intro u hu
    simp [S] at hu
    rcases hu with rfl|rfl
    · exact ⟨by decide,by decide,by decide,by omega,h61,h82⟩
    · exact ⟨by decide,by decide,by decide,hlow,h83,h86⟩
  have hdis : ∀ u ∈ S,∀ v ∈ S,u≠v → u.2 ≤ v.1 ∨ v.2 ≤ u.1 := by decide
  have hh := opposite_omission_blocks_budget 18 118 ys hg hm 47 (by omega) (by omega) 38 (by decide) S hs hdis
  have hc : S.card=2 := by decide
  rw [hc] at hh
  change (47+1-38)*2 ≤ k at hh
  omega
#print axioms opposite_blocks_18_118
end Erdos287
