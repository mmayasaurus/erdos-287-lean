module
public import AnchorMinimalEventually
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem eventually_min_mass_displacement_superlinear (C : Nat) :
    ∃ B : Nat,∀ a b : Nat, B  ≤  b → ∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      (∀ t : Nat, t  ≤  ys.length → b=a+ys.length+t →
          C*b < ∑ i : Fin (a::ys).length,(sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)) := by
  classical
  obtain ⟨B1,hB1⟩ := eventually_forbidden_blocks (100*(C+1))
  obtain ⟨B2,hB2⟩ := eventually_forbidden_suffix (100*(C+1))
  refine ⟨max (max B1 B2) (100000*(C+1)),?_⟩
  intro a b hb ys h hm t htn hr
  have hb0 : (100000*(C+1))  ≤  b := le_trans (le_max_right _ _) hb
  have hb1 : B1  ≤  b := (le_max_left B1 B2).trans ((le_max_left _ _).trans hb)
  have hb2 : B2  ≤  b := (le_max_right B1 B2).trans ((le_max_left _ _).trans hb)
  have hp : ∀ d  ∈  a::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := hp a (by simp)
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  obtain ⟨hlo,hhi⟩ := counterexample_endpoint_bounds a b ys h hm
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d  ∈  a::ys,d  ≤  b := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  let p := a+2*t
  let K := ∑ i : Fin (a::ys).length,(sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)
  change C*b<K
  by_contra hbad
  have hk : K ≤ C*b := by omega
  by_cases hpc : 10*p  ≤  9*b
  · obtain ⟨O,hOc,hO⟩ := hB2 b hb2 (a::ys) h hmax
    let J : Finset (Fin (a::ys).length) := Finset.Icc ⟨t,by simp;omega⟩ ⟨t+b/40,by simp;dsimp [p] at hpc;omega⟩
    have hJ : ∀ i  ∈  J,t  ≤  i.val := fun i hi=>(Finset.mem_Icc.mp hi).1
    have hJO : ∀ i  ∈  J,∀ d  ∈  O,sizeExtreme false a b (a::ys).length i.val<d ∧ d  ≤  b ∧ d∉a::ys := by
      intro i hi d hd
      have hi1 := hJ i hi
      have hi2 : i.val  ≤  t+b/40 := (Finset.mem_Icc.mp hi).2
      obtain ⟨hd1,hd2,hd3⟩ := hO d hd
      have hfi : sizeExtreme false a b (a::ys).length i.val  ≤  p+b/40 := by
        simp [sizeExtreme,p]
        omega
      exact ⟨by omega,by omega,hd3⟩
    have hJcard : J.card=b/40+1 := by
      dsimp [J]
      rw [Fin.card_Icc]
      change t+b/40+1-t=b/40+1
      omega
    have hbnd := suffix_forbidden_budget a b ys hg hm t htn hr J O hJ hJO
    rw [hJcard,hOc] at hbnd
    change (b/40+1)*(100*(C+1))  ≤  K at hbnd
    have hdiv : b ≤ 40*(b/40+1) := by omega
    have hh := Nat.mul_le_mul_left C hdiv
    have hh' : (40*C)*(b/40+1)<(100*(C+1))*(b/40+1) := Nat.mul_lt_mul_of_pos_right (show 40*C<100*(C+1) by omega) (by omega)
    nlinarith
  · obtain ⟨S,hSc,hS,hdis⟩ := hB1 b hb1 (a::ys) h hmax
    let i := t-b/40
    have hi : i  ≤  t := by dsimp [i];omega
    have hi0 : b/40  ≤  t := by dsimp [p] at hpc;omega
    have hiLen : i<(a::ys).length := by simp;omega
    let H := a+2*t-(a::ys)[t]'(by simp;omega)
    have hH : H*H  ≤  2*K := displacement_peak_square a b ys hg t htn hr
    have hsmall : 20*H<b := by
      by_contra hh
      have hbig : b  ≤  20*H := by omega
      have h1 := Nat.mul_le_mul hbig hbig
      have h2 : 2*K ≤ 2*C*b := by nlinarith
      have h3 : (100000*(C+1))*b  ≤  b*b := Nat.mul_le_mul_right b hb0
      nlinarith
    let ix : Fin (a::ys).length := ⟨i,hiLen⟩
    let tx : Fin (a::ys).length := ⟨t,by simp;omega⟩
    have hmon := displacement_monotone_to_pivot a b ys hg t htn hr ix tx (Or.inl ⟨hi,le_rfl⟩)
    have hfi : sizeExtreme false a b (a::ys).length i=a+2*i := by simp [sizeExtreme];omega
    have hft : sizeExtreme false a b (a::ys).length t=a+2*t := by simp [sizeExtreme];omega
    change sizeExtreme false a b (a::ys).length i-(a::ys)[i]  ≤  sizeExtreme false a b (a::ys).length t-(a::ys)[t]'(by simp;omega) at hmon
    rw [hfi,hft] at hmon
    change a+2*i-(a::ys)[i]  ≤  H at hmon
    have hxi : 8*b<10*(a::ys)[i] := by dsimp [p] at hpc;dsimp [i] at *;omega
    have hS' : ∀ u  ∈  S, a<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧ u.2<(a::ys)[i] ∧ u.1∉a::ys ∧ u.2∉a::ys := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS u hu
      exact ⟨by omega,h2,h4,by omega,h5,h6⟩
    have hbnd := opposite_omission_blocks_budget a b ys hg hm t htn hr i hi S hS' hdis
    rw [hSc] at hbnd
    change (t+1-i)*(100*(C+1))  ≤  K at hbnd
    dsimp [i] at hbnd
    have hdiv : b ≤ 40*(b/40+1) := by omega
    have hh := Nat.mul_le_mul_left C hdiv
    have hh' : t+1-(t-b/40)=b/40+1 := by omega
    rw [hh'] at hbnd
    have hh'' : (40*C)*(b/40+1)<(100*(C+1))*(b/40+1) := Nat.mul_lt_mul_of_pos_right (show 40*C < 100*(C+1) by omega) (by omega)
    nlinarith

#print axioms eventually_min_mass_displacement_superlinear
end Erdos287

namespace Erdos287
set_option maxHeartbeats 0
theorem eventually_max_mass_displacement_superlinear (C : Nat) :
    ∃ B : Nat,∀ a b : Nat, B  ≤  b → ∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      (∀ t : Nat, t ≤ ys.length → b+t=a+2*ys.length →
          C*b < ∑ i : Fin (a::ys).length,((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat)) := by
  classical
  obtain ⟨B1,hB1⟩ := eventually_forbidden_blocks (200*(C+1))
  obtain ⟨B2,hB2⟩ := eventually_forbidden_middle (200*(C+1))
  refine ⟨max (max B1 B2) (200000*(C+1)),?_⟩
  intro a b hb ys h hm t htn hr
  have hb0 : (200000*(C+1))  ≤  b := le_trans (le_max_right _ _) hb
  have hb1 : B1  ≤  b := (le_max_left B1 B2).trans ((le_max_left _ _).trans hb)
  have hb2 : B2  ≤  b := (le_max_right B1 B2).trans ((le_max_left _ _).trans hb)
  have hp : ∀ d  ∈  a::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := hp a (by simp)
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  obtain ⟨hlo,hhi⟩ := counterexample_endpoint_bounds a b ys h hm
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d  ∈  a::ys,d  ≤  b := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  let p := a+t
  let K := ∑ i : Fin (a::ys).length,((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat)
  change C*b<K
  by_contra hbad
  have hk : K ≤ C*b := by omega
  by_cases hpc : 3*p  ≤  2*b
  · obtain ⟨S,hSc,hS,hdis⟩ := hB1 b hb1 (a::ys) h hmax
    let i := t+b/100
    have hi : t  ≤  i := by dsimp [i];omega
    have hiLen : i  ≤  ys.length := by dsimp [i,p] at *;omega
    let H := (a::ys)[t]'(by simp;omega)-(a+t)
    have hH : H*H  ≤  2*K := max_displacement_peak_square a b ys hg t htn hr
    have hsmall : 100*H<b := by
      by_contra hh
      have hbig : b  ≤  100*H := by omega
      have h1 := Nat.mul_le_mul hbig hbig
      have h2 : 2*K ≤ 2*C*b := by nlinarith
      have h3 : (200000*(C+1))*b  ≤  b*b := Nat.mul_le_mul_right b hb0
      nlinarith
    have hdist := gap_index_distance (a::ys) hg t i hi (by simp;omega)
    have hxi : 10*(a::ys)[i]'(by simp;omega)<7*b := by dsimp [p,i,H] at *;omega
    have hS' : ∀ u  ∈  S, (a::ys)[i]'(by simp;omega)<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧ u.2<b ∧ u.1∉a::ys ∧ u.2∉a::ys := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS u hu
      exact ⟨by omega,h2,h4,by omega,h5,h6⟩
    have hbnd := max_opposite_omission_suffix_budget a b ys hg hm t htn hr i hi hiLen S hS' hdis
    rw [hSc] at hbnd
    change (i+1-t)*(200*(C+1))  ≤  K at hbnd
    dsimp [i] at hbnd
    have hdiv : b ≤ 100*(b/100+1) := by omega
    have hh := Nat.mul_le_mul_left C hdiv
    have hh' : (100*C)*(b/100+1)<(200*(C+1))*(b/100+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hlen : t+b/100+1-t=b/100+1 := by omega
    rw [hlen] at hbnd
    nlinarith
  · obtain ⟨O,hOc,hO⟩ := hB2 b hb2 (a::ys) h hmax
    let i := 3*b/5+1-a
    have hi : i  ≤  t := by dsimp [i,p] at *;omega
    let ix : Fin (a::ys).length := ⟨i,by simp;omega⟩
    have hfi : sizeExtreme true a b (a::ys).length ix.val=3*b/5+1 := by
      simp [sizeExtreme,ix,i]
      dsimp [p] at hpc
      omega
    have hO' : ∀ d  ∈  O,a  ≤  d ∧ d<sizeExtreme true a b (a::ys).length ix.val ∧ d∉a::ys := by
      intro d hd
      obtain ⟨h1,h2,h3⟩ := hO d hd
      rw [hfi]
      exact ⟨by omega,by omega,h3⟩
    have hbnd := max_prefix_forbidden_budget a b ys hg t htn hr ix hi O hO'
    rw [hOc] at hbnd
    change (t+1-i)*(200*(C+1))  ≤  K at hbnd
    have hlen : b ≤ 100*(t+1-i) := by dsimp [i,p] at *;omega
    have hh := Nat.mul_le_mul_left C hlen
    have hpos : 0<t+1-i := by omega
    have hh' : (100*C)*(t+1-i)<(200*(C+1))*(t+1-i) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    nlinarith

#print axioms eventually_max_mass_displacement_superlinear
end Erdos287
