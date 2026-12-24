module
public import AnchorArithmetic168
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Gap validity persists in a prefix and in a suffix. -/
theorem smallGaps_prefix (xs ys : List Nat) (hg : smallGaps (xs++ys)) :
    smallGaps xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b zs =>
      obtain ⟨h1,h2,h3⟩ := hg
      exact ⟨h1,h2,ih h3⟩

theorem smallGaps_suffix (xs ys : List Nat) (hg : smallGaps (xs++ys)) :
    smallGaps ys := by
  induction xs with
  | nil => exact hg
  | cons a xs ih =>
    apply ih
    cases h : xs++ys with
    | nil => trivial
    | cons b zs =>
      rw [List.cons_append,h] at hg
      exact hg.2.2

/-- A list of increasing anchors can be split from an increasing
denominator list as a chain of contiguous segments. The lower
bound charges each anchor once. -/
def anchorChainExtra : List Nat → ℚ
  | [] | [_] => 0
  | a::b::xs => anchorMinMass a b - 1/(a:ℚ) + anchorChainExtra (b::xs)

theorem anchor_chain_mass_lower (a : Nat) (anchors ys : List Nat)
    (ha : 0<a) (hs : (a::anchors).Pairwise (· < ·))
    (hmem : ∀ d∈a::anchors,d∈a::ys)
    (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys)) :
    1/(a:ℚ) + anchorChainExtra (a::anchors) ≤ unitSum (a::ys) := by
  induction anchors generalizing a ys with
  | nil =>
    simp only [anchorChainExtra,add_zero,unitSum,List.map_cons,List.sum_cons]
    have hn : 0≤(ys.map (fun d : Nat =>(1:ℚ)/(d:ℚ))).sum := by
      apply List.sum_nonneg
      intro d hd
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hd
      positivity
    linarith
  | cons b rest ih =>
    have hab : a<b := (List.pairwise_cons.mp hs).1 b (by simp)
    have hbmem := hmem b (by simp)
    have hbys : b∈ys := by
      rcases List.mem_cons.mp hbmem with h|h
      · omega
      · exact h
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hbys
    have hwhole : a::(pre++b::post)=(a::pre++[b])++post := by simp [List.append_assoc]
    have hpre := smallGaps_prefix (a::pre++[b]) post (hwhole ▸ hg)
    have hpost := smallGaps_suffix (a::pre) (b::post) (by simpa using hg)
    have hpb : ∀ d∈a::(pre++[b]),0<d := by
      intro d hd
      apply hp d
      simp only [List.mem_cons,List.mem_append,List.mem_singleton] at *
      tauto
    have h1 := anchor_min_mass_lower a b (pre++[b]) ha hpb (by simpa using hpre) (by simp)
    have h2 := ih b post (ha.trans hab) (List.pairwise_cons.mp hs).2 (by
      intro d hd
      have hd' := hmem d (by simp [hd])
      have hbd : b≤d := by
        rcases List.mem_cons.mp hd with rfl|hd
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ hd).le
      have hord := smallGaps_ordered _ hg
      have hnotpre : d∉a::pre := by
        intro hpre'
        have hpair := List.pairwise_append.mp (show ((a::pre)++b::post).Pairwise (· < ·) by simpa using hord)
        have hdlt := hpair.2.2 d hpre' b (by simp)
        omega
      exact (List.mem_append.mp (show d∈(a::pre)++b::post by simpa using hd')).resolve_left hnotpre)
      (by intro d hd; exact hp d (by simp [hd])) hpost
    have h3 : unitSum (a::(pre++[b]))=unitSum (a::pre)+1/(b:ℚ) := by
      change unitSum ((a::pre)++[b])=_
      rw [unitSum_append]
      simp [unitSum]
    rw [h3] at h1
    simp only [anchorChainExtra]
    change _ ≤ unitSum ((a::pre)++b::post)
    rw [unitSum_append]
    linarith

#print axioms anchor_chain_mass_lower
end Erdos287
