module
public import RowMassScale
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
/-- Any two-pattern row contributes either zero or exactly the one
nonzero packet's reciprocal mass. -/
theorem two_pattern_mass (xs packet : List Nat) (H : Nat)
    (hH : 0<H) (hp : ∀ d∈xs,0<d)
    (hpat : quotientRow xs H∈[[],packet]) :
    unitSum (xs.filter (fun d=>decide (H∣d)))=0 ∨
    unitSum (xs.filter (fun d=>decide (H∣d)))=unitSum packet/(H:ℚ) := by
  let cs := quotientRow xs H
  have hcs : ∀ c∈cs,0<c := by
    intro c hc
    have hh := (quotientRow_mem xs H c hH).mp hc
    have hd := hp _ hh
    by_contra h
    have h0 : c=0 := by omega
    simp [h0] at hd
  have heq : cs.map (fun c=>H*c)=xs.filter (fun d=>decide (H∣d)) := by
    unfold cs quotientRow
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (xs.filter (fun d=>decide (H∣d)))]
    apply List.map_congr_left
    intro d hd
    have hdiv : H∣d := of_decide_eq_true (List.mem_filter.mp hd).2
    simpa [Function.comp_def,Nat.mul_comm] using Nat.div_mul_cancel hdiv
  rw [←heq,unitSum_scale cs H hH hcs]
  rcases List.mem_cons.mp hpat with h|h
  · left; change cs=[] at h; simp [h,unitSum]
  · right
    have h' : cs=packet := by simpa [cs] using h
    rw [h']
/-- An observed selected site forces the nonzero row and fixes its mass. -/
theorem two_pattern_mass_of_selected (xs packet : List Nat) (H c : Nat)
    (hH : 0<H) (hp : ∀ d∈xs,0<d) (hpat : quotientRow xs H∈[[],packet])
    (hc : H*c∈xs) :
    unitSum (xs.filter (fun d=>decide (H∣d)))=unitSum packet/(H:ℚ) := by
  have hm := (quotientRow_mem xs H c hH).mpr hc
  have he : quotientRow xs H=packet := by
    rcases List.mem_cons.mp hpat with h|h
    · rw [h] at hm; simp at hm
    · simpa using h
  have hcs : ∀ d∈packet,0<d := by
    intro d hd
    have h := hp _ ((quotientRow_mem xs H d hH).mp (he.symm ▸ hd))
    by_contra hn
    have hz : d=0 := by omega
    simp [hz] at h
  have hmap : packet.map (fun c=>H*c)=xs.filter (fun d=>decide (H∣d)) := by
    rw [←he]
    unfold quotientRow
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (xs.filter (fun d=>decide (H∣d)))]
    apply List.map_congr_left
    intro d hd
    have hdiv : H∣d := of_decide_eq_true (List.mem_filter.mp hd).2
    simpa [Function.comp_def,Nat.mul_comm] using Nat.div_mul_cancel hdiv
  rw [←hmap,unitSum_scale packet H hH hcs]
#print axioms two_pattern_mass
#print axioms two_pattern_mass_of_selected
end Erdos287
