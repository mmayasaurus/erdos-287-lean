import SubsetFourierExact
import Mathlib.Analysis.Complex.Exponential
open scoped BigOperators
namespace Erdos287

/-- If a zero-sum-free row has a very large number of subsets, not
    every nontrivial Fourier coefficient can be tiny. This exact
    finite triangle-inequality bridge uses no analytic estimate. -/
theorem zero_free_fourier_large_frequency (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (B:ℝ)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,w j)≠0)
    (hgap:(p:ℝ)+(p-1:ℕ)*B<(2:ℝ)^J.card) :
    ∃ t:ZMod p,t≠0 ∧ B<‖∏ j∈J,(1+ZMod.stdAddChar (t*w j))‖ := by
  classical
  let F := fun t:ZMod p=>∏ j∈J,(1+ZMod.stdAddChar (t*w j))
  have hF0 : F 0=(2:ℂ)^J.card := by
    simp [F,AddChar.map_zero_eq_one,Finset.prod_const]
    norm_num
  have htotal : ∑ t:ZMod p,F t=(p:ℂ) := zero_free_character_identity p J w hzero
  have hsplit := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ (0:ZMod p))
  rw [htotal,hF0] at hsplit
  by_contra! hbound
  have hnorm : ‖∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,F t‖≤(p-1:ℕ)*B := by
    calc
      _≤∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,‖F t‖ := norm_sum_le _ _
      _≤∑ _t∈(Finset.univ:Finset (ZMod p)).erase 0,B :=
        Finset.sum_le_sum (fun t ht=>hbound t (Finset.ne_of_mem_erase ht))
      _=_ := by simp [Finset.card_erase_of_mem,ZMod.card]
  have htri : ‖(2:ℂ)^J.card‖≤‖(p:ℂ)‖+‖∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,F t‖ := by
    have he : (2:ℂ)^J.card=(p:ℂ)-(∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,F t) := by
      linear_combination hsplit
    rw [he]
    exact norm_sub_le _ _
  simp only [norm_pow,Complex.norm_ofNat,Complex.norm_natCast] at htri
  linarith

#print axioms zero_free_fourier_large_frequency
end Erdos287
