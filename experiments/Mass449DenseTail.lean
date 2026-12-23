module
public import SizeClassLift
@[expose] public section
namespace Erdos287
def massWeights449 : List Nat := (List.range' 1 36).map (144403552893600/·)
/-- Enumerate only the omitted pair. -/
def omittedPairs (ws : List Nat) : List Nat :=
  match ws with
  | [] => []
  | w::vs => (vs.map (w+·))++omittedPairs vs
theorem omittedPairs_clear : (omittedPairs massWeights449).filter
    (fun x=>x%449==massWeights449.sum%449)=[massWeights449.sum-582529177250999] := by decide +kernel
#print axioms omittedPairs_clear
end Erdos287
namespace Erdos287
/-- Complementing (sum,size) in a fixed list of weights gives
the omitted sum and cardinality, without enumerating the retained subset. -/
theorem subsetSumSize_complement (ws : List Nat) :
    ∀ x∈subsetSumSize ws,∃ y∈subsetSumSize ws,
      x.1+y.1=ws.sum ∧ x.2+y.2=ws.length := by
  induction ws with
  | nil =>
    intro x hx
    simp [subsetSumSize] at hx
    subst x
    exact ⟨(0,0),by simp [subsetSumSize],by simp,by simp⟩
  | cons w vs ih =>
    intro x hx
    rw [subsetSumSize] at hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨y,hy,h1,h2⟩ := ih x hx
      refine ⟨(w+y.1,y.2+1),?_,?_,?_⟩
      · rw [subsetSumSize]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
      · simp only [List.sum_cons]; omega
      · simp only [List.length_cons]; omega
    · obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,hy,h1,h2⟩ := ih x' hx'
      refine ⟨y,?_,?_,?_⟩
      · rw [subsetSumSize]
        exact List.mem_append_left _ hy
      · simp only [List.sum_cons]; omega
      · simp only [List.length_cons]; omega

theorem subsetSizeOne (ws : List Nat) :
    ∀ x∈subsetSumSize ws,x.2=1 → x.1∈ws := by
  induction ws with
  | nil => intro x h hs; simp [subsetSumSize] at h; subst x; simp at hs
  | cons w vs ih =>
    intro x hx hs
    rw [subsetSumSize] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact List.mem_cons_of_mem _ (ih x hx hs)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hzero : y.2=0 := by simp at hs; omega
      have zero : ∀ vs : List Nat,∀ y∈subsetSumSize vs,y.2=0 → y.1=0 := by
        intro z
        induction z with
        | nil => intro y hy _; simp [subsetSumSize] at hy; subst y; rfl
        | cons a as ia =>
          intro y hy hz
          rw [subsetSumSize] at hy
          rcases List.mem_append.mp hy with hy|hy
          · exact ia y hy hz
          · obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hy
            simp at hz
      simp [zero vs y hy hzero]

theorem subsetSizeTwo (ws : List Nat) :
    ∀ x∈subsetSumSize ws,x.2=2 → x.1∈omittedPairs ws := by
  induction ws with
  | nil => intro x h hs; simp [subsetSumSize] at h; subst x; simp at hs
  | cons w vs ih =>
    intro x hx hs
    rw [subsetSumSize] at hx
    rcases List.mem_append.mp hx with hx|hx
    · rw [omittedPairs]
      exact List.mem_append_right _ (ih x hx hs)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have h1 : y.2=1 := by simp at hs; omega
      rw [omittedPairs]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y.1,subsetSizeOne vs y hy h1,rfl⟩)
#print axioms subsetSumSize_complement
#print axioms subsetSizeTwo
end Erdos287
namespace Erdos287
theorem mass449_size34_exact_via_complement (m : Nat)
    (h : (m,34)∈subsetSumSize massWeights449) (hr : m%449=0) :
    m=582529177250999 := by
  obtain ⟨y,hy,h1,h2⟩ := subsetSumSize_complement massWeights449 (m,34) h
  have hn : massWeights449.length=36 := by decide +kernel
  have hy2 : y.2=2 := by simp at h2; omega
  have hy1 := subsetSizeTwo massWeights449 y hy hy2
  have hh : y.1%449=massWeights449.sum%449 := by
    rw [←h1]
    simp only
    rw [Nat.add_mod,hr,Nat.zero_add,Nat.mod_mod]
  have hm : y.1∈(omittedPairs massWeights449).filter (fun x=>x%449==massWeights449.sum%449) :=
    List.mem_filter.mpr ⟨hy1,by simp [hh]⟩
  rw [omittedPairs_clear] at hm
  have he := List.mem_singleton.mp hm
  have hb : 582529177250999≤massWeights449.sum := by decide +kernel
  simp only at h1
  omega
#print axioms mass449_size34_exact_via_complement
end Erdos287
namespace Erdos287
theorem omittedOne_clear : massWeights449.filter
    (fun x=>x%449==massWeights449.sum%449)=[massWeights449.sum-597663910035599] := by decide +kernel
theorem mass449_size35_exact_via_complement (m : Nat)
    (h : (m,35)∈subsetSumSize massWeights449) (hr : m%449=0) :
    m=597663910035599 := by
  obtain ⟨y,hy,h1,h2⟩ := subsetSumSize_complement massWeights449 (m,35) h
  have hn : massWeights449.length=36 := by decide +kernel
  have hy2 : y.2=1 := by simp at h2; omega
  have hy1 := subsetSizeOne massWeights449 y hy hy2
  have hh : y.1%449=massWeights449.sum%449 := by
    rw [←h1]
    simp only
    rw [Nat.add_mod,hr,Nat.zero_add,Nat.mod_mod]
  have hm : y.1∈massWeights449.filter (fun x=>x%449==massWeights449.sum%449) :=
    List.mem_filter.mpr ⟨hy1,by simp [hh]⟩
  rw [omittedOne_clear] at hm
  have he := List.mem_singleton.mp hm
  have hb : 597663910035599≤massWeights449.sum := by decide +kernel
  simp only at h1
  omega
#print axioms mass449_size35_exact_via_complement
end Erdos287
