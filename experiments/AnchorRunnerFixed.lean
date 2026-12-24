module
public import AnchorRunnerUp
public import AnchorMassChain
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

def allFixedIncrementGE (F : List Nat) (c : ℚ) : List Nat → Prop
  | [] | [_] => True
  | a::b::xs => ((b=a+1 ∨ (b=a+2 ∧ a+1∈F)) ∨ c≤runnerIncrement a b) ∧ allFixedIncrementGE F c (b::xs)

/-- For a prescribed anchor chain, a path either attains exactly the
minimum or its excess is at least the least permitted segment increment.
The endpoints must be the first and last anchors. -/
theorem anchor_chain_fixed_runner_lower (a b : Nat) (as ys F : List Nat) (c : ℚ)
    (hc : 0<c) (ha : 0<a) (hs : (a::as).Pairwise (· < ·))
    (hmem : ∀ d∈a::as,d∈a::ys)
    (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hb : (a::as).getLast (by simp)=b) (hm : (a::ys).getLast (by simp)=b)
    (hinc : allFixedIncrementGE F c (a::as)) (havoid : ∀ x∈F,x∉a::ys) :
    unitSum (a::ys)=1/(a:ℚ)+anchorChainExtra (a::as) ∨
    1/(a:ℚ)+anchorChainExtra (a::as)+c≤unitSum (a::ys) := by
  induction as generalizing a ys with
  | nil =>
    have hab : a=b := by simpa using hb
    have hz : ys=[] := by
      cases ys with
      | nil => rfl
      | cons d ds =>
        have hlast : (d::ds).getLast (by simp)=a := by simpa [hab] using hm
        have hmem' : a∈d::ds := hlast ▸ List.getLast_mem (by simp)
        exact (lt_irrefl _ ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hmem')).elim
    subst ys
    left
    simp [anchorChainExtra,unitSum]
  | cons d ds ih =>
    obtain ⟨hinc1,hinc2⟩ := hinc
    have had : a<d := (List.pairwise_cons.mp hs).1 _ (by simp)
    have hdmem := hmem d (by simp)
    have hdys : d∈ys := by
      rcases List.mem_cons.mp hdmem with h|h
      · omega
      · exact h
    obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hdys
    have hw : a::(pre++d::post)=(a::pre++[d])++post := by simp [List.append_assoc]
    have hpre := smallGaps_prefix (a::pre++[d]) post (hw ▸ hg)
    have hpost := smallGaps_suffix (a::pre) (d::post) (by simpa using hg)
    have hpb : ∀ x∈a::(pre++[d]),0<x := by
      intro x hx; apply hp x
      simp only [List.mem_cons,List.mem_append] at *
      tauto
    have h1 := anchor_runner_lower a d (pre++[d]) ha hpb (by simpa using hpre) (by simp)
    have h2 := ih d post (ha.trans had) (List.pairwise_cons.mp hs).2 (by
      intro x hx
      have hx' := hmem x (by simp [hx])
      have hdx : d≤x := by
        rcases List.mem_cons.mp hx with rfl|hx
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ hx).le
      have hord := smallGaps_ordered _ hg
      have hnotpre : x∉a::pre := by
        intro hpre'
        have hpair := List.pairwise_append.mp (show ((a::pre)++d::post).Pairwise (· < ·) by simpa using hord)
        have hlt := hpair.2.2 x hpre' d (by simp)
        omega
      exact (List.mem_append.mp (show x∈(a::pre)++d::post by simpa using hx')).resolve_left hnotpre)
      (by intro x hx; exact hp x (by simp [hx])) hpost (by simpa using hb)
      (by simpa [List.getLast_append] using hm) hinc2 (by
      intro x hx hxmem
      exact havoid x hx (by simp only [List.mem_cons,List.mem_append] at *; tauto))
    have h3 : unitSum (a::(pre++[d]))=unitSum (a::pre)+1/(d:ℚ) := by
      change unitSum ((a::pre)++[d])=_
      rw [unitSum_append]
      simp [unitSum]
    have h4 : unitSum (a::(pre++d::post))=unitSum (a::pre)+unitSum (d::post) := by
      exact unitSum_append (a::pre) (d::post)
    simp only [anchorChainExtra]
    rw [h4]
    rcases h1 with h1|h1
    · have hh : unitSum (a::(pre++[d]))=anchorMinMass a d := by rw [h1,anchor_greedy_mass]
      rw [h3] at hh
      rcases h2 with h2|h2
      · left; linarith
      · right; linarith
    · have hmin := anchor_min_mass_lower a d (pre++[d]) ha hpb (by simpa using hpre) (by simp)
      rw [h3] at h1 hmin
      rcases hinc1 with hshort|hbound
      · have hnodup := smallGaps_ordered (a::(pre++[d])) (by simpa using hpre)
        have hnil : pre=[] := by
          cases pre with
          | nil => rfl
          | cons x xs =>
            have hax := (List.pairwise_cons.mp hnodup).1 x (by simp)
            have hxd := (List.pairwise_cons.mp (List.pairwise_cons.mp hnodup).2).1 d (by simp)
            rcases hshort with hshort|⟨hshort,hF⟩
            · omega
            · have hx : x=a+1 := by omega
              have hnot := havoid (a+1) hF
              exfalso
              apply hnot
              simp [←hx]
        subst pre
        have hh : unitSum [a,d]=anchorMinMass a d := by
          rcases hshort with hshort|⟨hshort,_⟩
          · rw [hshort,anchor_min_one]
            simp [unitSum]
          · rw [hshort,anchor_min_step a (a+2) (by omega),anchor_min_equal]
            simp [unitSum]
        simp only [List.nil_append] at h3
        rw [hh] at h3
        rcases h2 with h2|h2
        · left; linarith
        · right; linarith
      · rcases h2 with h2|h2
        · right; linarith
        · right; linarith
theorem anchor_chain_fixed_runner_excludes (a b : Nat) (as ys F : List Nat) (c : ℚ)
    (hc : 0<c) (ha : 0<a) (hs : (a::as).Pairwise (· < ·))
    (hmem : ∀ d∈a::as,d∈a::ys) (hp : ∀ d∈a::ys,0<d)
    (hg : smallGaps (a::ys)) (hb : (a::as).getLast (by simp)=b)
    (hm : (a::ys).getLast (by simp)=b) (hinc : allFixedIncrementGE F c (a::as)) (havoid : ∀ x∈F,x∉a::ys)
    (he : unitSum (a::ys)=1)
    (hl : 1/(a:ℚ)+anchorChainExtra (a::as)<1)
    (hu : 1<1/(a:ℚ)+anchorChainExtra (a::as)+c) : False := by
  rcases anchor_chain_fixed_runner_lower a b as ys F c hc ha hs hmem hp hg hb hm hinc havoid with h|h
  · rw [he] at h
    linarith
  · rw [he] at h
    linarith

#print axioms anchor_chain_fixed_runner_excludes
#print axioms anchor_chain_fixed_runner_lower
end Erdos287
