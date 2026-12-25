module
public import GapSeparatorMenu
@[expose] public section
namespace Erdos287

/-- At equal mass, a state requiring fewer selected future sites is
at least as useful for every possible extension. -/
def maskSubsumes (a b : CutMaskState) : Prop := a.1=b.1∧a.2⊆b.2
instance maskSubsumes_dec (a b : CutMaskState) : Decidable (maskSubsumes a b) := by
  unfold maskSubsumes
  infer_instance

theorem maskSubsumes_refl (s : CutMaskState) : maskSubsumes s s := ⟨rfl,fun _ h=>h⟩
theorem maskSubsumes_trans (a b c : CutMaskState)
    (h1 : maskSubsumes a b) (h2 : maskSubsumes b c) : maskSubsumes a c :=
  ⟨h1.1.trans h2.1,h1.2.trans h2.2⟩

def pruneInsert (s : CutMaskState) (L : List CutMaskState) : List CutMaskState :=
  if L.any (fun t=>decide (maskSubsumes t s)) then L
  else s::L.filter (fun t=>!decide (maskSubsumes s t))

def pruneMaskStates : List CutMaskState→List CutMaskState
  | []=>[]
  | s::L=>pruneInsert s (pruneMaskStates L)

theorem pruneInsert_subset (s : CutMaskState) (L : List CutMaskState) :
    ∀ t∈pruneInsert s L,t∈s::L := by
  intro t ht
  unfold pruneInsert at ht
  split at ht
  · exact List.mem_cons_of_mem _ ht
  · rcases List.mem_cons.mp ht with rfl|hm
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp hm).1

theorem pruneInsert_covers (s : CutMaskState) (L : List CutMaskState) :
    ∀ t∈s::L,∃ u∈pruneInsert s L,maskSubsumes u t := by
  intro t ht
  unfold pruneInsert
  split
  next h=>
    rcases List.mem_cons.mp ht with rfl|ht
    · obtain ⟨u,hu,he⟩ := List.any_eq_true.mp h
      exact ⟨u,hu,of_decide_eq_true he⟩
    · exact ⟨t,ht,maskSubsumes_refl _⟩
  next h=>
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨t,by simp,maskSubsumes_refl _⟩
    · by_cases hh : maskSubsumes s t
      · exact ⟨s,by simp,hh⟩
      · exact ⟨t,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ht,by simp [hh]⟩),maskSubsumes_refl _⟩

theorem pruneMaskStates_subset (L : List CutMaskState) :
    ∀ t∈pruneMaskStates L,t∈L := by
  induction L with
  | nil=>simp [pruneMaskStates]
  | cons s L ih=>
    intro t ht
    have hh := pruneInsert_subset s (pruneMaskStates L) t ht
    rcases List.mem_cons.mp hh with rfl|h
    · simp
    · exact List.mem_cons_of_mem _ (ih t h)

theorem pruneMaskStates_covers (L : List CutMaskState) :
    ∀ t∈L,∃ u∈pruneMaskStates L,maskSubsumes u t := by
  induction L with
  | nil=>simp
  | cons s L ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact pruneInsert_covers t (pruneMaskStates L) t (by simp)
    · obtain ⟨v,hv,hvt⟩ := ih t h
      obtain ⟨u,hu,huv⟩ := pruneInsert_covers s (pruneMaskStates L) v (by simp [hv])
      exact ⟨u,hu,maskSubsumes_trans u v t huv hvt⟩

/-- Each transition respects subsumption: the same binary choice remains
allowed, and the next mask is contained in the original next mask. -/
theorem gapMaskStep_monotone (d : ℕ) (N M₁ M₂ W : Finset ℕ) (x : Bool)
    (h : M₁⊆M₂) (hw : gapMaskStep d N M₂ x=some W) :
    ∃ W' : Finset ℕ,gapMaskStep d N M₁ x=some W'∧W'⊆W := by
  cases x
  · by_cases hm : d∈M₂
    · rw [gapMaskStep_reject d N M₂ hm] at hw
      contradiction
    · have hm' : d∉M₁ := fun hd=>hm (h hd)
      rw [gapMaskStep_omit d N M₂ hm] at hw
      have hW := Option.some.inj hw
      refine ⟨(M₁.erase d)∪N,gapMaskStep_omit d N M₁ hm',?_⟩
      rw [←hW]
      exact Finset.union_subset_union (Finset.erase_subset_erase d h) (fun _ h=>h)
  · rw [gapMaskStep_keep] at hw
    have hW := Option.some.inj hw
    refine ⟨M₁.erase d,gapMaskStep_keep d N M₁,?_⟩
    rw [←hW]
    exact Finset.erase_subset_erase d h

theorem oneSite_subsumed (A B d : ℕ) (N : Finset ℕ) (f : Bool)
    (s t z : CutMaskState) (hA : 0<A) (hd : 0<d)
    (hst : maskSubsumes s t) (hz : z∈oneSiteCarry A B d N f [t]) :
    ∃ w∈oneSiteCarry A B d N f [s],maskSubsumes w z := by
  obtain ⟨v,hv,x,hf,hm,he,hb⟩ := (oneSiteCarry_mem A B d N f [t] z hA hd).mp hz
  have hvt : v=t := by simpa using hv
  subst v
  obtain ⟨M,hm',hsub⟩ := gapMaskStep_monotone d N s.2 t.2 z.2 x hst.2 hm
  refine ⟨(z.1,M),(oneSiteCarry_mem A B d N f [s] _ hA hd).mpr ⟨s,by simp,x,hf,hm',?_,hb⟩,rfl,hsub⟩
  simpa [hst.1] using he

#print axioms pruneMaskStates_subset
#print axioms pruneMaskStates_covers
#print axioms gapMaskStep_monotone
#print axioms oneSite_subsumed
end Erdos287

namespace Erdos287
/-- Every original next state still has a subsuming representative
when the entire input state list is replaced by such representatives. -/
theorem oneSite_list_subsumed (A B d : ℕ) (N : Finset ℕ) (f : Bool)
    (X Y : List CutMaskState) (hA : 0<A) (hd : 0<d)
    (h : ∀ t∈Y,∃ s∈X,maskSubsumes s t) :
    ∀ z∈oneSiteCarry A B d N f Y,∃ w∈oneSiteCarry A B d N f X,maskSubsumes w z := by
  intro z hz
  obtain ⟨t,ht,x,hf,hm,he,hb⟩ := (oneSiteCarry_mem A B d N f Y z hA hd).mp hz
  obtain ⟨s,hs,hst⟩ := h t ht
  obtain ⟨M,hm',hsub⟩ := gapMaskStep_monotone d N s.2 t.2 z.2 x hst.2 hm
  refine ⟨(z.1,M),(oneSiteCarry_mem A B d N f X _ hA hd).mpr ⟨s,hs,x,hf,hm',?_,hb⟩,rfl,hsub⟩
  simpa [hst.1] using he

abbrev AntichainInstruction := ℕ×ℕ×ℕ×Finset ℕ×Bool
def runPruned (S : List CutMaskState) (T : List AntichainInstruction) : List CutMaskState :=
  T.foldl (fun s (A,B,d,N,f)=>pruneMaskStates (oneSiteCarry A B d N f s)) S

def runUnpruned (S : List CutMaskState) (T : List AntichainInstruction) : List CutMaskState :=
  T.foldl (fun s (A,B,d,N,f)=>oneSiteCarry A B d N f s) S

theorem pruned_run_subsumes (X Y : List CutMaskState) (T : List AntichainInstruction)
    (hp : ∀ t∈T,0<t.1∧0<t.2.2.1)
    (h : ∀ t∈Y,∃ s∈X,maskSubsumes s t) :
    ∀ z∈runUnpruned Y T,∃ w∈runPruned X T,maskSubsumes w z := by
  induction T generalizing X Y with
  | nil=>exact h
  | cons t T ih=>
    rcases t with ⟨A,B,d,N,f⟩
    have hpos := hp (A,B,d,N,f) (by simp)
    unfold runUnpruned runPruned
    simp only [List.foldl_cons]
    apply ih _ _ (fun t ht=>hp t (by simp [ht]))
    intro z hz
    obtain ⟨w,hw,hs⟩ := oneSite_list_subsumed A B d N f X Y hpos.1 hpos.2 h z hz
    obtain ⟨v,hv,hvw⟩ := pruneMaskStates_covers _ w hw
    exact ⟨v,hv,maskSubsumes_trans v w z hvw hs⟩

/-- If an actual final state has the empty requirement mask, a
subsuming representative is the same final state. -/
theorem pruned_accepts (S : List CutMaskState) (T : List AntichainInstruction)
    (hp : ∀ t∈T,0<t.1∧0<t.2.2.1)
    (h : ((1,∅):CutMaskState)∈runUnpruned S T) :
    ((1,∅):CutMaskState)∈runPruned S T := by
  obtain ⟨w,hw,hsub⟩ := pruned_run_subsumes S S T hp (fun t ht=>⟨t,ht,maskSubsumes_refl t⟩) _ h
  have hEq : w=(1,∅) := Prod.ext hsub.1 (Finset.subset_empty.mp hsub.2)
  rwa [hEq] at hw
#print axioms oneSite_list_subsumed
#print axioms pruned_run_subsumes
#print axioms pruned_accepts
end Erdos287

namespace Erdos287
/-- Pruned states remain actual reachable states, so the converse
acceptance result also holds. -/
theorem oneSiteCarry_subset (A B d : ℕ) (N : Finset ℕ) (f : Bool)
    (X Y : List CutMaskState) (hA : 0<A) (hd : 0<d)
    (h : ∀ x∈X,x∈Y) :
    ∀ z∈oneSiteCarry A B d N f X,z∈oneSiteCarry A B d N f Y := by
  intro z hz
  obtain ⟨s,hs,x,hf,hm,he,hb⟩ := (oneSiteCarry_mem A B d N f X z hA hd).mp hz
  exact (oneSiteCarry_mem A B d N f Y z hA hd).mpr ⟨s,h s hs,x,hf,hm,he,hb⟩

theorem pruned_run_subset (X Y : List CutMaskState) (T : List AntichainInstruction)
    (hp : ∀ t∈T,0<t.1∧0<t.2.2.1) (h : ∀ t∈X,t∈Y) :
    ∀ z∈runPruned X T,z∈runUnpruned Y T := by
  induction T generalizing X Y with
  | nil=>exact h
  | cons t T ih=>
    rcases t with ⟨A,B,d,N,f⟩
    have hpos := hp (A,B,d,N,f) (by simp)
    unfold runUnpruned runPruned
    simp only [List.foldl_cons]
    apply ih _ _ (fun t ht=>hp t (by simp [ht]))
    intro z hz
    exact oneSiteCarry_subset A B d N f X Y hpos.1 hpos.2 h z (pruneMaskStates_subset _ z hz)

theorem pruned_accepts_iff (S : List CutMaskState) (T : List AntichainInstruction)
    (hp : ∀ t∈T,0<t.1∧0<t.2.2.1) :
    ((1,∅):CutMaskState)∈runPruned S T ↔ ((1,∅):CutMaskState)∈runUnpruned S T :=
  ⟨fun h=>pruned_run_subset S S T hp (fun _ h=>h) _ h,pruned_accepts S T hp⟩
#print axioms pruned_accepts_iff
end Erdos287
