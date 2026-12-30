import CompactSupportedGrid
import AnchorJointDP
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Arbitrary modular weights, so the DP needs no global LCM. -/
def supportedReachPair (m:ℕ) (w:ℕ→ℕ) : List ℕ→List ℕ×List ℕ
 | [] => ([0],[0])
 | d::ds =>
    let prev:=supportedReachPair m w ds
    let take:=prev.1.map (fun r=>(w d+r)%m)
    (unionNat take prev.2,take)

def supportedReach (m:ℕ) (w:ℕ→ℕ) (prev:Bool) (L:List ℕ):List ℕ :=
 if prev then (supportedReachPair m w L).1 else (supportedReachPair m w L).2

theorem supportedReach_cons (m:ℕ) (w:ℕ→ℕ) (prev:Bool) (d:ℕ) (ds:List ℕ):
    supportedReach m w prev (d::ds)=
    let take:=(supportedReach m w true ds).map (fun r=>(w d+r)%m)
    if prev then unionNat take (supportedReach m w false ds) else take := by cases prev <;> rfl

theorem supported_reach_complete (m:ℕ) (w:ℕ→ℕ) (S:ℕ→Bool)
    (prev:Bool) (L:List ℕ) (h:gapTailOK S prev L):
    ((L.filter S).map w).sum%m∈supportedReach m w prev L := by
  induction L generalizing prev with
  | nil => simp [supportedReach,supportedReachPair]
  | cons d ds ih =>
    change (prev=true ∨ S d=true) ∧ gapTailOK S (S d) ds at h
    cases hs:S d with
    | false =>
      have hp:prev=true:=h.1.resolve_right (by simp [hs])
      have hr:=ih false (by simpa [hs] using h.2)
      simp only [List.filter_cons,hs,Bool.false_eq_true,ite_false,supportedReach_cons,hp,ite_true]
      exact mem_unionNat.mpr (Or.inr hr)
    | true =>
      have hr:=ih true (by simpa [hs] using h.2)
      have ht:(w d+((ds.filter S).map w).sum)%m∈
        (supportedReach m w true ds).map (fun r=>(w d+r)%m):=
        List.mem_map.mpr ⟨_,hr,by rw [Nat.add_mod_mod]⟩
      simp only [List.filter_cons,hs,ite_true,List.map_cons,List.sum_cons,supportedReach_cons]
      cases prev
      · exact ht
      · exact mem_unionNat.mpr (Or.inl ht)

theorem supportedReachingAnchors (m:ℕ) (w:ℕ→ℕ) (a b:ℕ) (L:List ℕ) (S:ℕ→Bool)
    (h:gapTailOK S true L) (hdiv:m∣w a+w b+((L.filter S).map w).sum) :
    ∃ r∈supportedReach m w true L, (w a+w b+r)%m=0 := by
  refine ⟨((L.filter S).map w).sum%m,supported_reach_complete m w S true L h,?_⟩
  rw [Nat.add_mod_mod]
  exact Nat.mod_eq_zero_of_dvd hdiv

#print axioms supported_reach_complete
#print axioms supportedReachingAnchors
end Erdos287
