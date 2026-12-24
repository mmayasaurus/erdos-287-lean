module
public import AnchorPrimeForbidden
public import AnchorMaxCountSufficient
public import GapLogRatio
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Endpoint bounds for all counterexamples, independent of the cardinality. -/
theorem counterexample_endpoint_bounds (a b : Nat) (ys : List Nat)
    (h : Counterexample (a::ys)) (hm : (a::ys).getLast (by simp)=b) :
    b<8*a ∧ 2*a ≤ b+1 := by
  have hp : ∀ d ∈ a::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := hp a (by simp)
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hratio := gap_minimum_exp_bound a ys ha hg he
  rw [hm] at hratio
  have hex : Real.exp 2<8 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have hpos := Real.exp_pos 1
    have hh := Real.exp_one_lt_d9
    nlinarith
  have haq : (0:ℝ)<a := by exact_mod_cast ha
  have hb8 : b<8*a := by
    exact_mod_cast (hratio.trans_lt (mul_lt_mul_of_pos_right hex haq))
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hspan := gap_index_distance (a::ys) hg 0 ys.length (by omega) (by simp)
  rw [hlast] at hspan
  simp only [List.getElem_cons_zero] at hspan
  have hmin : ∀ d ∈ a::ys,a ≤ d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hd).le
  have hsum : unitSum (a::ys)  ≤  ((a::ys).length:ℚ)/a := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
    have ht (i : Fin (a::ys).length) : (1:ℚ)/((a::ys)[i.val]:ℚ)  ≤  1/(a:ℚ) := by
      have hd := hmin _ (List.getElem_mem (l:=a::ys) i.isLt)
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hd)
    calc
      _  ≤  ∑ i : Fin (a::ys).length,(1:ℚ)/a := Finset.sum_le_sum (fun i _=>ht i)
      _ = _ := by simp [div_eq_mul_inv]
  rw [he] at hsum
  have hac : (0:ℚ)<a := by exact_mod_cast ha
  have hcard : a ≤ (a::ys).length := by exact_mod_cast (show (a:ℚ) ≤ ((a::ys).length:ℚ) by have hh := (le_div_iff₀ hac).mp hsum; simpa using hh)
  simp only [List.length_cons] at hcard
  exact ⟨hb8,by omega⟩

/-- For sufficiently large endpoints, a counterexample cannot have
the longest harmonic-feasible cardinality, provided the next length exists.
No unproved prime-distribution hypothesis is used. -/
theorem eventually_maximal_cardinality_excluded :
    ∃ B : Nat,∀ a b : Nat, B ≤ b → ∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      (∀ t : Nat, 0<t → t ≤ ys.length → b=a+ys.length+t →
          1<sizeMinMass a b ((a::ys).length+1) → False) := by
  classical
  obtain ⟨B1,hB1⟩ := eventually_forbidden_blocks 1000
  obtain ⟨B2,hB2⟩ := eventually_forbidden_suffix 1000
  refine ⟨max (max B1 B2) 100000,?_⟩
  intro a b hb ys h hm t ht htn hr hnext
  have hb0 : 100000 ≤ b := le_trans (le_max_right _ _) hb
  have hb1 : B1 ≤ b := (le_max_left B1 B2).trans ((le_max_left _ _).trans hb)
  have hb2 : B2 ≤ b := (le_max_right B1 B2).trans ((le_max_left _ _).trans hb)
  have hp : ∀ d ∈ a::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := hp a (by simp)
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  obtain ⟨hlo,hhi⟩ := counterexample_endpoint_bounds a b ys h hm
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d ∈ a::ys,d ≤ b := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  let p := a+2*t
  let K := ∑ i : Fin (a::ys).length,(sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)
  have hkprod : K*(p-1)<(b-1)*(b-2) := max_count_displacement a b ys ha hp hg hm he t ht htn hr hnext
  have hk : K<8*b := by
    by_contra hh
    have hpp : b ≤ 8*(p-1) := by dsimp [p];omega
    have hKK : 8*b ≤ K := by omega
    have h1 := Nat.mul_le_mul hKK (le_refl (p-1))
    have h2 := Nat.mul_le_mul_left b hpp
    have h3 : (b-1)*(b-2) ≤ b*b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  by_cases hpc : 10*p ≤ 9*b
  · obtain ⟨O,hOc,hO⟩ := hB2 b hb2 (a::ys) h hmax
    let J : Finset (Fin (a::ys).length) := Finset.Icc ⟨t,by simp;omega⟩ ⟨t+b/40,by simp;dsimp [p] at hpc;omega⟩
    have hJ : ∀ i ∈ J,t ≤ i.val := fun i hi=>(Finset.mem_Icc.mp hi).1
    have hJO : ∀ i ∈ J,∀ d ∈ O,sizeExtreme false a b (a::ys).length i.val<d ∧ d ≤ b ∧ d∉a::ys := by
      intro i hi d hd
      have hi1 := hJ i hi
      have hi2 : i.val ≤ t+b/40 := (Finset.mem_Icc.mp hi).2
      obtain ⟨hd1,hd2,hd3⟩ := hO d hd
      have hfi : sizeExtreme false a b (a::ys).length i.val ≤ p+b/40 := by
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
    change (b/40+1)*1000 ≤ K at hbnd
    omega
  · obtain ⟨S,hSc,hS,hdis⟩ := hB1 b hb1 (a::ys) h hmax
    let i := t-b/40
    have hi : i ≤ t := by dsimp [i];omega
    have hi0 : b/40 ≤ t := by dsimp [p] at hpc;omega
    have hiLen : i<(a::ys).length := by simp;omega
    let H := a+2*t-(a::ys)[t]'(by simp;omega)
    have hH : H*H ≤ 2*K := displacement_peak_square a b ys hg t htn hr
    have hsmall : 20*H<b := by
      by_contra hh
      have hbig : b ≤ 20*H := by omega
      have h1 := Nat.mul_le_mul hbig hbig
      have h2 : 2*K<16*b := by omega
      have h3 : 100000*b ≤ b*b := Nat.mul_le_mul_right b hb0
      nlinarith
    let ix : Fin (a::ys).length := ⟨i,hiLen⟩
    let tx : Fin (a::ys).length := ⟨t,by simp;omega⟩
    have hmon := displacement_monotone_to_pivot a b ys hg t htn hr ix tx (Or.inl ⟨hi,le_rfl⟩)
    have hfi : sizeExtreme false a b (a::ys).length i=a+2*i := by simp [sizeExtreme];omega
    have hft : sizeExtreme false a b (a::ys).length t=a+2*t := by simp [sizeExtreme];omega
    change sizeExtreme false a b (a::ys).length i-(a::ys)[i] ≤ sizeExtreme false a b (a::ys).length t-(a::ys)[t]'(by simp;omega) at hmon
    rw [hfi,hft] at hmon
    change a+2*i-(a::ys)[i] ≤ H at hmon
    have hxi : 8*b<10*(a::ys)[i] := by dsimp [p] at hpc;dsimp [i] at *;omega
    have hS' : ∀ u ∈ S, a<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧ u.2<(a::ys)[i] ∧ u.1∉a::ys ∧ u.2∉a::ys := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS u hu
      exact ⟨by omega,h2,h4,by omega,h5,h6⟩
    have hbnd := opposite_omission_blocks_budget a b ys hg hm t htn hr i hi S hS' hdis
    rw [hSc] at hbnd
    change (t+1-i)*1000 ≤ K at hbnd
    dsimp [i] at hbnd
    omega
#print axioms counterexample_endpoint_bounds
#print axioms eventually_maximal_cardinality_excluded
end Erdos287
