module
public import GapLowerMass
public import GapDefectExact
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Exact lower mass for one segment from a to b. The first
ceil((b-a)/2) entries are compared with the maximal-gap progression,
and the final entry contributes its own reciprocal. -/
def anchorMinMass (a b : Nat) : ℚ :=
  (∑ i ∈ Finset.range ((b-a+1)/2), (1:ℚ)/(a+2*i)) + 1/(b:ℚ)

theorem anchor_min_mass_lower (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hpos : ∀ d∈a::ys,0<d)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b) :
    anchorMinMass a b ≤ unitSum (a::ys) := by
  let xs := a::ys
  let j := (b-a+1)/2
  have hb : b∈xs := hm ▸ List.getLast_mem (by simp [xs])
  have hs := gap_span_bound a ys hg b hb
  have hj : j≤ys.length := by dsimp [j]; omega
  let pre := xs.take j
  let tail := xs.drop j
  have hlen : pre.length=j := by
    change (xs.take j).length=j
    rw [List.length_take,Nat.min_eq_left (by dsimp [xs]; omega)]
  have hpre : (∑ i ∈ Finset.range j,(1:ℚ)/(a+2*i))≤unitSum pre := by
    unfold unitSum
    rw [←List.ofFn_getElem_eq_map,List.sum_ofFn]
    rw [←hlen, ←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro i hi
    have hidx : i.val<xs.length := by
      have hi0 := i.isLt
      have hprelen : pre.length≤xs.length := by dsimp [pre]; simp
      exact hi0.trans_le hprelen
    have hget : pre[i.val] = xs[i.val] := by simp [pre,List.getElem_take]
    rw [hget]
    have hbound := small_gaps_index_bound a ys hg i.val hidx
    have hp : 0<xs[i.val] := hpos _ (List.getElem_mem _)
    have hp' : (0:ℚ)<(xs[i.val]:Nat) := by exact_mod_cast hp
    have hden : (0:ℚ)<a+2*(i.val:ℚ) := by positivity
    apply (div_le_div_iff₀ hden hp').mpr
    have hle : ((xs[i.val]:Nat):ℚ)≤(a+2*i.val:Nat) := by exact_mod_cast hbound
    push_cast at hle
    simpa using hle
  have htail : b∈tail := by
    have hh : j<xs.length := by dsimp [xs];omega
    have hlast : xs[xs.length-1] = b := (List.getElem_length_sub_one_eq_getLast (by simp [xs])).trans hm
    apply List.mem_iff_getElem.mpr
    have htidx : xs.length-1-j < tail.length := by simp [tail];omega
    refine ⟨xs.length-1-j, htidx, ?_⟩
    rw [show tail[xs.length-1-j] = xs[j+(xs.length-1-j)] by simp [tail,List.getElem_drop]]
    simpa [show j+(xs.length-1-j)=xs.length-1 by omega] using hlast
  have ht : (1:ℚ)/b≤unitSum tail := by
    unfold unitSum
    apply List.single_le_sum
    · intro d hd
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hd
      positivity
    · exact (List.mem_map).mpr ⟨b,htail,rfl⟩
  have hall : pre++tail=xs := List.take_append_drop j xs
  have hadd := unitSum_append pre tail
  rw [hall] at hadd
  dsimp [anchorMinMass]
  change (∑ i ∈ Finset.range j,(1:ℚ)/(a+2*i))+1/(b:ℚ)≤unitSum xs
  linarith

/-- Splitting at a selected anchor gives a lower bound equal to
the sum of the separate segment minima minus the repeated anchor. -/
theorem anchor_split_mass_lower (a b c : Nat) (pre post : List Nat)
    (ha : 0<a) (hb : 0<b)
    (hp : ∀ d∈a::pre++[b],0<d) (hq : ∀ d∈b::post,0<d)
    (hgp : smallGaps (a::pre++[b])) (hgq : smallGaps (b::post))
    (hc : (b::post).getLast (by simp)=c) :
    anchorMinMass a b + anchorMinMass b c - 1/(b:ℚ) ≤ unitSum ((a::pre)++b::post) := by
  have h1 := anchor_min_mass_lower a b (pre++[b]) ha hp hgp (by simp)
  have h2 := anchor_min_mass_lower b c post hb hq hgq hc
  change unitSum (a::(pre++[b])) ≥ anchorMinMass a b at h1
  have h3 : unitSum (a::(pre++[b])) = unitSum (a::pre)+1/(b:ℚ) := by
    change unitSum ((a::pre)++[b]) = _
    rw [unitSum_append]
    simp [unitSum]
  rw [h3] at h1
  rw [unitSum_append]
  linarith

/-- The segment bound is attained by the greedy maximal-gap list. -/
def anchorGreedy (a b : Nat) : List Nat :=
  (List.range ((b-a+1)/2)).map (fun i=>a+2*i) ++ [b]

theorem anchor_greedy_mass (a b : Nat) :
    unitSum (anchorGreedy a b)=anchorMinMass a b := by
  rw [anchorGreedy,unitSum_append]
  unfold anchorMinMass unitSum
  simp only [List.map_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_def,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1

#print axioms anchor_split_mass_lower
#print axioms anchor_greedy_mass
#print axioms anchor_min_mass_lower
end Erdos287
