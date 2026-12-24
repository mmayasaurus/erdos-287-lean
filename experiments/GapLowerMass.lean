module
public import GapLowerSpan
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Every selected entry is at most the first plus twice its index. -/
theorem small_gaps_index_bound (a : Nat) (ys : List Nat) (hg : smallGaps (a::ys))
    (i : Nat) (hi : i < (a::ys).length) : (a::ys)[i] ≤ a+2*i := by
  induction ys generalizing a i with
  | nil =>
    have : i=0 := by simp at hi; omega
    subst i
    simp
  | cons c zs ih =>
    obtain ⟨hac,hc,hrest⟩ := hg
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < (c::zs).length := by simpa using hi
      have hh := ih c hrest i hi'
      simp only [List.getElem_cons_succ]
      omega

/-- The first denominator and length give a universal lower bound
on the reciprocal sum by comparing with the maximal-gap progression. -/
theorem gap_two_mass_lower (a : Nat) (ys : List Nat)
    (ha : 0<a) (hg : smallGaps (a::ys)) :
    (∑ i : Fin (a::ys).length, (1:ℚ)/(a+2*(i:Nat))) ≤ unitSum (a::ys) := by
  unfold unitSum
  rw [←List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i hmem
  have hp := small_gaps_index_bound a ys hg i.val i.isLt
  have hpos : 0 < (a::ys)[i.val] := by
    have ho := smallGaps_ordered (a::ys) hg
    cases i with
    | mk i hi =>
      cases i with
      | zero => simpa using ha
      | succ j =>
        have hpair := (List.pairwise_cons.mp ho).1 _ (List.getElem_mem (l:=ys) (n:=j) (by simpa using hi))
        simpa using ha.trans hpair
  have h1 : (0:ℚ)<((a::ys)[i.val]:Nat) := by exact_mod_cast hpos
  have h2 : (0:ℚ)<(a+2*i.val:Nat) := by exact_mod_cast (show 0<a+2*i.val by omega)
  push_cast at h2
  apply (div_le_div_iff₀ h2 h1).mpr
  have h3 : (((a::ys)[i.val]:Nat):ℚ)≤(a+2*i.val:Nat) := by exact_mod_cast hp
  push_cast at h3
  simpa using h3
#print axioms small_gaps_index_bound
#print axioms gap_two_mass_lower
end Erdos287
