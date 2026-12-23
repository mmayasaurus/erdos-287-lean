module
public import CompactListStep
public import CompactSublistBridge
@[expose] public section
namespace Erdos287
theorem compact_list_unforced_bound (p : Nat) (hp : 0<p) (xs cs : List Nat) (w : Nat→Nat)
    (h : xs.Sublist cs) (U : Nat) (hm : (xs.map w).sum%p=0)
    (ht : (compactList p ((cs.map w).map (fun v=>(v,false))))[0]?.getD none=some U) :
    (xs.map w).sum≤U := by
  obtain ⟨u,hu,hle⟩ := compactMass_sound p hp _ _ (sublist_conditional_empty _ _ (h.map w))
  simp only [hm] at hu
  rw [←compact_list_eq p hp] at hu
  change (compactList p ((cs.map w).map (fun v=>(v,false))))[0]?.getD none=some u at hu
  rw [ht] at hu
  simp at hu
  omega

theorem compact_list_forced_bound (p : Nat) (hp : 0<p) (xs cs : List Nat) (w : Nat→Nat) (j U : Nat)
    (h : xs.Sublist cs) (hj : j∈xs) (hn : cs.Nodup)
    (hm : (xs.map w).sum%p=0)
    (ht : (compactList p (cs.map (fun c=>(w c,c==j))))[0]?.getD none=some U) :
    (xs.map w).sum≤U := by
  obtain ⟨u,hu,hle⟩ := compactMass_sound p hp _ _ (sublist_conditional_mark xs cs w j h hj hn)
  simp only [hm] at hu
  rw [←compact_list_eq p hp] at hu
  change (compactList p (cs.map (fun c=>(w c,c==j))))[0]?.getD none=some u at hu
  rw [ht] at hu
  simp at hu
  omega

theorem compact_list_forced_impossible (p : Nat) (hp : 0<p) (xs cs : List Nat) (w : Nat→Nat) (j : Nat)
    (h : xs.Sublist cs) (hj : j∈xs) (hn : cs.Nodup)
    (hm : (xs.map w).sum%p=0)
    (ht : (compactList p (cs.map (fun c=>(w c,c==j))))[0]?.getD none=none) : False := by
  obtain ⟨u,hu,_⟩ := compactMass_sound p hp _ _ (sublist_conditional_mark xs cs w j h hj hn)
  simp only [hm] at hu
  rw [←compact_list_eq p hp] at hu
  change (compactList p (cs.map (fun c=>(w c,c==j))))[0]?.getD none=some u at hu
  rw [ht] at hu
  simp at hu
#print axioms compact_list_unforced_bound
#print axioms compact_list_forced_bound
#print axioms compact_list_forced_impossible
end Erdos287
