module
public import AnchorQuantitativePrimeBand
public import AnchorFullInterior
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- When the minimum-mass pivot is at most 90% of the endpoint,
the displacement has a quantitative lower bound of order b²/log b. -/
theorem eventually_min_mass_suffix_quantitative :
    ∃ B : Nat,∀ a b : Nat,B  ≤  b→∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      ∀ t : Nat,t  ≤  ys.length → b=a+ys.length+t → 10*(a+2*t)  ≤  9*b →
      (b:ℝ)^2/1600   ≤   (∑ i : Fin (a::ys).length,
        (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat):Nat) * Real.log b := by
  classical
  obtain ⟨B,hB⟩ := eventually_prime_count_band (19/20) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 100,?_⟩
  intro a b hb ys h hm t ht hr hpc
  have hb100 : 100  ≤  b := (le_max_right _ _).trans hb
  have hbq : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  obtain ⟨O,hOc,hO⟩ := hB b ((le_max_left _ _).trans hb)
  have hg := h.2.2.1
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d  ∈  a::ys,d  ≤  b := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  let J : Finset (Fin (a::ys).length) := Finset.Icc ⟨t,by simp;omega⟩ ⟨t+b/40,by simp;omega⟩
  have hJ : ∀ i  ∈  J,t  ≤  i.val := fun i hi=>(Finset.mem_Icc.mp hi).1
  have hJO : ∀ i  ∈  J,∀ d  ∈  O,sizeExtreme false a b (a::ys).length i.val<d ∧ d  ≤  b ∧ d∉a::ys := by
    intro i hi d hd
    have hi1 := hJ i hi
    have hi2 : i.val  ≤  t+b/40 := (Finset.mem_Icc.mp hi).2
    obtain ⟨hpr,hd1,hd2⟩ := hO d hd
    have hdlo : 19*b<20*d := by exact_mod_cast (show 19*(b:ℝ)<20*(d:ℝ) by linarith)
    have hdhi : d  ≤  b := by exact_mod_cast (show (d:ℝ)  ≤  b by simpa using hd2)
    have hno := (prime_or_double_forbidden (a::ys) b d h hmax hpr (by omega) (by omega)).1
    have hfi : sizeExtreme false a b (a::ys).length i.val  ≤  a+2*t+b/40 := by simp [sizeExtreme];omega
    exact ⟨by omega,hdhi,hno⟩
  have hJcard : J.card=b/40+1 := by
    dsimp [J]
    rw [Fin.card_Icc]
    change t+b/40+1-t=b/40+1
    omega
  have hK := suffix_forbidden_budget a b ys hg hm t ht hr J O hJ hJO
  rw [hJcard] at hK
  let K := ∑ i : Fin (a::ys).length,
        (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)
  have hKq : ((b/40+1:Nat):ℝ)*O.card  ≤  (K:ℝ) := by exact_mod_cast hK
  have hlog : 0  ≤  Real.log b := Real.log_nonneg (by exact_mod_cast (show 1  ≤  b by omega))
  have hmul := mul_le_mul_of_nonneg_right hKq hlog
  have hbc : (b:ℝ)/40  ≤  ((b/40+1:Nat):ℝ) := by
    have hh : b  ≤  40*(b/40+1) := by omega
    have hh' : (b:ℝ)  ≤  40*((b/40+1:Nat):ℝ) := by exact_mod_cast hh
    linarith
  have hcount : (b:ℝ)/40  ≤  (O.card:ℝ)*Real.log b := by norm_num at hOc; linarith
  have hmul2 := mul_le_mul hbc hcount (by positivity) (by positivity)
  change (b:ℝ)^2/1600  ≤  (K:ℝ)*Real.log b
  nlinarith
#print axioms eventually_min_mass_suffix_quantitative
end Erdos287
namespace Erdos287
/-- Dual quantitative estimate for a far-right maximum-mass pivot. -/
theorem eventually_max_mass_prefix_quantitative :
    ∃ B : Nat,∀ a b : Nat,B ≤ b→∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      ∀ t : Nat,t ≤ ys.length → b+t=a+2*ys.length → 2*b<3*(a+t) →
      (b:ℝ)^2/4000  ≤  (∑ i : Fin (a::ys).length,
        ((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat):Nat) * Real.log b := by
  classical
  obtain ⟨B,hB⟩ := eventually_prime_count_band (11/20) (3/5) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 100,?_⟩
  intro a b hb ys h hm t ht hr hpc
  have hb100 : 100 ≤ b := (le_max_right _ _).trans hb
  have hbq : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  obtain ⟨O,hOc,hO⟩ := hB b ((le_max_left _ _).trans hb)
  have hg := h.2.2.1
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d ∈ a::ys,d ≤ b := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have ⟨_,ha⟩ := counterexample_endpoint_bounds a b ys h hm
  let i := 3*b/5+1-a
  have hi : i ≤ t := by dsimp [i];omega
  let ix : Fin (a::ys).length := ⟨i,by simp;omega⟩
  have href : sizeExtreme true a b (a::ys).length ix.val=3*b/5+1 := by
    simp [sizeExtreme,ix,i]
    omega
  have hO' : ∀ p ∈ O,a ≤ p ∧ p<sizeExtreme true a b (a::ys).length ix.val ∧ p∉a::ys := by
    intro p hp
    obtain ⟨hpr,h1,h2⟩ := hO p hp
    have h1' : 11*b<20*p := by exact_mod_cast (show 11*(b:ℝ)<20*(p:ℝ) by linarith)
    have h2' : 5*p ≤ 3*b := by exact_mod_cast (show 5*(p:ℝ) ≤ 3*(b:ℝ) by linarith)
    have hno := (prime_or_double_forbidden (a::ys) b p h hmax hpr (by omega) (by omega)).1
    rw [href]
    exact ⟨by omega,by omega,hno⟩
  have hK := max_prefix_forbidden_budget a b ys hg t ht hr ix hi O hO'
  let K := ∑ j : Fin (a::ys).length,((a::ys)[j.val]-sizeExtreme true a b (a::ys).length j.val:Nat)
  have hKq : ((t+1-i:Nat):ℝ)*O.card ≤ (K:ℝ) := by exact_mod_cast hK
  have hlog : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have hmul := mul_le_mul_of_nonneg_right hKq hlog
  have hbc : (b:ℝ)/100 ≤ ((t+1-i:Nat):ℝ) := by
    have hh : b ≤ 100*(t+1-i) := by dsimp [i];omega
    have hh' : (b:ℝ) ≤ 100*((t+1-i:Nat):ℝ) := by exact_mod_cast hh
    linarith
  have hcount : (b:ℝ)/40 ≤ (O.card:ℝ)*Real.log b := by norm_num at hOc;linarith
  have hmul2 := mul_le_mul hbc hcount (by positivity) (by positivity)
  change (b:ℝ)^2/4000 ≤ (K:ℝ)*Real.log b
  nlinarith
#print axioms eventually_max_mass_prefix_quantitative
end Erdos287
