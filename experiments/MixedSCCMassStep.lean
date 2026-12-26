import MixedBlockSafePath
open scoped BigOperators
namespace Erdos287

/-- Signed displacement of any set of changes, not necessarily
    matched, has absolute reciprocal mass at most site count/a. -/
theorem mixed_mass_step_bound (A B F : Finset ℕ) (a : ℕ)
    (ha:0<a) (hA:∀ n∈A,a≤n) (hB:∀ n∈B,a≤n) :
    |(∑ n∈mixedMask A B F,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)|≤
      (F.card:ℚ)/a := by
  classical
  let R := (B\A)∩F
  let D := (A\B)∩F
  have hR : R⊆F := Finset.inter_subset_right
  have hD : D⊆F := Finset.inter_subset_right
  have hdis : Disjoint R D := Finset.disjoint_left.mpr (by
    intro n hn hn'
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn').1).1)
  have hc : R.card+D.card≤F.card := by
    rw [←Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card (Finset.union_subset hR hD)
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hbound (S : Finset ℕ) (hs:∀ n∈S,a≤n) :
      ∑ n∈S,(1:ℚ)/n≤(S.card:ℚ)/a := by
    calc
      _ ≤ ∑ _n∈S,1/(a:ℚ) := Finset.sum_le_sum (by
        intro n hn
        have hn' : (0:ℚ)<n := by exact_mod_cast ha.trans_le (hs n hn)
        exact (div_le_div_iff_of_pos_left (by norm_num) hn' ha').2 (by exact_mod_cast hs n hn))
      _ = _ := by simp [div_eq_mul_inv]
  have hbr := hbound R (fun n hn=>hB n (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).1)
  have hbd := hbound D (fun n hn=>hA n (Finset.mem_sdiff.mp (Finset.mem_inter.mp hn).1).1)
  have hpR : 0≤∑ n∈R,(1:ℚ)/n := Finset.sum_nonneg (fun _ _=>by positivity)
  have hpD : 0≤∑ n∈D,(1:ℚ)/n := Finset.sum_nonneg (fun _ _=>by positivity)
  rw [mixed_mass_change]
  have he : ((∑ n∈A,(1:ℚ)/n)+signedDelta A B (fun n=>(1:ℚ)/n) F)-(∑ n∈A,(1:ℚ)/n)
      = signedDelta A B (fun n=>(1:ℚ)/n) F := by ring
  rw [he]
  change |(∑ n∈R,(1:ℚ)/n)-(∑ n∈D,(1:ℚ)/n)|≤(F.card:ℚ)/a
  have hcc : ((R.card:ℚ)+(D.card:ℚ))≤F.card := by exact_mod_cast hc
  have hdiv := div_le_div_of_nonneg_right hcc ha'.le
  rw [add_div] at hdiv
  rw [abs_le]
  constructor <;> linarith

#print axioms mixed_mass_step_bound
end Erdos287
