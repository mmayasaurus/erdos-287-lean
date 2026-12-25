module
public import DivisorStaircase
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Extrema of cleared reciprocal mass for a suffix with
exact prefix-group and total counts. None denotes infeasibility. -/
def mergeBounds (a b : Option (ℕ×ℕ)) : Option (ℕ×ℕ) :=
  match a,b with
  | none,b => b
  | a,none => a
  | some (l,h),some (l',h') => some (min l l',max h h')

def shiftBounds (w : ℕ) (a : Option (ℕ×ℕ)) : Option (ℕ×ℕ) :=
  a.map (fun z=>(w+z.1,w+z.2))

def containsMass (b : Option (ℕ×ℕ)) (v : ℕ) : Prop :=
  ∃ z, b=some z ∧ z.1≤v ∧ v≤z.2

theorem shift_contains (b : Option (ℕ×ℕ)) (v w : ℕ) (h : containsMass b v) :
    containsMass (shiftBounds w b) (w+v) := by
  rcases h with ⟨⟨lo,hi⟩,rfl,h1,h2⟩
  exact ⟨(w+lo,w+hi),rfl,Nat.add_le_add_left h1 _,Nat.add_le_add_left h2 _⟩

theorem merge_contains_left (a b : Option (ℕ×ℕ)) (v : ℕ)
    (h : containsMass a v) : containsMass (mergeBounds a b) v := by
  obtain ⟨⟨lo,hi⟩,rfl,h1,h2⟩ := h
  cases b with
  | none => exact ⟨_,rfl,h1,h2⟩
  | some z =>
    obtain ⟨l,h⟩ := z
    exact ⟨_,rfl,(min_le_left _ _).trans h1,h2.trans (le_max_left _ _)⟩

theorem merge_contains_right (a b : Option (ℕ×ℕ)) (v : ℕ)
    (h : containsMass b v) : containsMass (mergeBounds a b) v := by
  obtain ⟨⟨lo,hi⟩,rfl,h1,h2⟩ := h
  cases a with
  | none => exact ⟨_,rfl,h1,h2⟩
  | some z =>
    obtain ⟨l,h⟩ := z
    exact ⟨_,rfl,(min_le_right _ _).trans h1,h2.trans (le_max_right _ _)⟩

/-- Table lookup for exact counts, with the preceding selection
bit as the boundary state. The base row accepts only zero counts. -/
def countEnvelope (D c : ℕ) : List ℕ→Bool→ℕ→ℕ→Option (ℕ×ℕ)
  | [],_,k,l => if k=0 ∧ l=0 then some (0,0) else none
  | d::ds,prev,k,l =>
    let n := if d≤c then 1 else 0
    let take := if n≤k ∧ 1≤l then
       shiftBounds (D/d) (countEnvelope D c ds true (k-n) (l-1)) else none
    if prev then mergeBounds take (countEnvelope D c ds false k l) else take

def groupCount (c : ℕ) (S : List ℕ) : ℕ :=
  (S.filter (fun d=>decide (d≤c))).length

theorem countEnvelope_complete (D c : ℕ) (L : List ℕ) (S : ℕ→Bool)
    (prev : Bool) (hgap : gapTailOK S prev L) :
    containsMass (countEnvelope D c L prev
      (groupCount c (L.filter S)) (L.filter S).length)
      (((L.filter S).map (fun d=>D/d)).sum) := by
  induction L generalizing prev with
  | nil => simp [containsMass,countEnvelope,groupCount]
  | cons d ds ih =>
    change (prev=true ∨ S d=true) ∧ gapTailOK S (S d) ds at hgap
    cases hd : S d with
    | false =>
      have hprev : prev=true := hgap.1.resolve_right (by simp [hd])
      subst prev
      have htail := ih false (by simpa [hd] using hgap.2)
      simp only [List.filter_cons,hd,Bool.false_eq_true,ite_false,countEnvelope,ite_true]
      exact merge_contains_right _ _ _ htail
    | true =>
      have htail := ih true (by simpa [hd] using hgap.2)
      cases prev <;> by_cases hc : d≤c <;>
        simp [hd,groupCount,hc,countEnvelope] at * <;>
        first
        | exact shift_contains _ _ _ htail
        | exact merge_contains_left _ _ _ (shift_contains _ _ _ htail)

#print axioms countEnvelope_complete
end Erdos287

namespace Erdos287
/-- Bottom-up table for both preceding-site states and bounded
prefix/total counts. Dense tables avoid traversing binary paths. -/
abbrev CountTable := Array (Array (Option (ℕ×ℕ)×Option (ℕ×ℕ)))

def lookupCount (T : CountTable) (p : Bool) (k l : ℕ) : Option (ℕ×ℕ) :=
  let v := ((T[k]?).getD #[])[l]?.getD (none,none)
  if p then v.1 else v.2

def countTableStep (D c K N d : ℕ) (T : CountTable) : CountTable :=
    let n := if d≤c then 1 else 0
    Array.ofFn (fun (k:Fin (K+1))=>Array.ofFn (fun (l:Fin (N+1))=>
      let take := if n≤k.val ∧ 1≤l.val then
       shiftBounds (D/d) (lookupCount T true (k.val-n) (l.val-1)) else none
      (mergeBounds take (lookupCount T false k.val l.val),take)))

def countTable (D c K N : ℕ) : List ℕ→CountTable
  | [] => Array.ofFn (fun (k:Fin (K+1))=>Array.ofFn (fun (l:Fin (N+1))=>
      let v := if k.val=0 ∧ l.val=0 then some (0,0) else none
      (v,v)))
  | d::ds => countTableStep D c K N d (countTable D c K N ds)

theorem countTable_correct (D c K N : ℕ) (L : List ℕ) (p : Bool) (k l : ℕ)
    (hk : k≤K) (hl : l≤N) :
    lookupCount (countTable D c K N L) p k l=countEnvelope D c L p k l := by
  induction L generalizing p k l with
  | nil =>
    cases p <;> simp [lookupCount,countTable,countEnvelope,hk,hl]
  | cons d ds ih =>
    have hn : k-(if d≤c then 1 else 0)≤K := (Nat.sub_le _ _).trans hk
    have hln : l-1≤N := (Nat.sub_le _ _).trans hl
    have htake := ih true (k-(if d≤c then 1 else 0)) (l-1) hn hln
    have hskip := ih false k l hk hl
    have htake' := htake
    have hskip' := hskip
    simp only [lookupCount,ite_true,Bool.false_eq_true,ite_false] at htake' hskip'
    cases p <;> simp only [lookupCount,countTable,countTableStep,countEnvelope,Bool.false_eq_true,ite_false,ite_true] <;>
      simp [hk,hl] <;>
      by_cases hc : d≤c <;> simp [hc] at htake' ⊢ <;>
      rw [htake'] <;> rw [hskip']

#print axioms countTable_correct
end Erdos287

namespace Erdos287
def excludesCount (T : CountTable) (p : Bool) (k l target : ℕ) : Bool :=
  match lookupCount T p k l with
  | none => true
  | some z => decide (target<z.1 ∨ z.2<target)

theorem excludes_count_sound (D c K N : ℕ) (L : List ℕ) (S : ℕ→Bool)
    (prev : Bool) (hgap : gapTailOK S prev L) (target : ℕ)
    (hk : groupCount c (L.filter S)≤K) (hl : (L.filter S).length≤N)
    (hcheck : excludesCount (countTable D c K N L) prev
      (groupCount c (L.filter S)) (L.filter S).length target=true) :
    ((L.filter S).map (fun d=>D/d)).sum≠target := by
  intro hs
  have h := countEnvelope_complete D c L S prev hgap
  rw [hs,←countTable_correct D c K N L prev _ _ hk hl] at h
  obtain ⟨z,hz,hlo,hhi⟩ := h
  simp only [excludesCount,hz] at hcheck
  exact (by omega : ¬(target<z.1 ∨ z.2<target)) (of_decide_eq_true hcheck)

def allCountsExcluded (T : CountTable) (p : Bool) (K N target : ℕ) : Bool :=
  (List.range (K+1)).all (fun k=>(List.range (N+1)).all (fun l=>excludesCount T p k l target))

theorem all_counts_excluded_sound (D c K N : ℕ) (L : List ℕ) (S : ℕ→Bool)
    (prev : Bool) (hgap : gapTailOK S prev L) (target : ℕ)
    (hk : groupCount c (L.filter S)≤K) (hl : (L.filter S).length≤N)
    (hcheck : allCountsExcluded (countTable D c K N L) prev K N target=true) :
    ((L.filter S).map (fun d=>D/d)).sum≠target := by
  apply excludes_count_sound D c K N L S prev hgap target hk hl
  have h1 := List.all_eq_true.mp hcheck
    (groupCount c (L.filter S)) (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp h1 (L.filter S).length (List.mem_range.mpr (by omega))

/-- Translate the table certificate back into the original
rational gap-list question, imposing the two endpoints separately. -/
theorem count_gap_interval_obstruction (a b c D K N : ℕ) (B : List ℕ)
    (hab : a<b)
    (hD : ∀ d∈Finset.Icc a b,0<d∧d∣D)
    (ho : B.Pairwise (·<·))
    (hb : ∀ d∈B,a≤d∧d≤b)
    (hends : a∈B∧b∈B)
    (hg : ∀ d,a≤d→d<b→d∈B∨d+1∈B)
    (hK : groupCount c (List.range' (a+1) (b-a-1))≤K) (hN : b-a-1≤N)
    (hc : allCountsExcluded (countTable D c K N (List.range' (a+1) (b-a-1)))
      true K N (D-D/a-D/b)=true)
    (hs : unitSum B=1) : False := by
  let S : ℕ→Bool := fun d=>decide (d∈B)
  let L := List.range' (a+1) (b-a-1)
  have hL : gapTailOK S true L := gap_tail_from_edges S (a+1) (b-a-1) true (Or.inl rfl)
    (fun n hn hz=>by simpa [S] using hg n (by omega) (by omega))
  have hfull : (List.range' a (b-a+1)).Pairwise (·<·) := List.pairwise_lt_range'
  have hEq : (List.range' a (b-a+1)).filter S=B := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (hfull.filter _) ho
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist ho (hfull.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by have h:=hb d hd;omega),decide_eq_true hd⟩
  have hsort : (List.range' a (b-a+1)).filter S=[a]++L.filter S++[b] := by
    have hsplit : List.range' a (b-a+1)=[a]++L++[b] := by
      have he : b-a+1=1+(b-a-1)+1 := by omega
      rw [he,←List.range'_append,←List.range'_append]
      simp [L,List.range']
      omega
    rw [hsplit,List.filter_append,List.filter_append]
    simp [S,hends.1,hends.2]
  have hpB : ∀ d∈B,0<d∧d∣D := fun d hd=>hD d (Finset.mem_Icc.mpr (hb d hd))
  have hsum := sum_div_eq_of_cleared D B (fun d hd=>(hpB d hd).1)
    (fun d hd=>(hpB d hd).2) ((unitSum_one_iff _ (fun d hd=>(hpB d hd).1)).mp hs)
  rw [←hEq,hsort] at hsum
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hsum
  have htarget : ((L.filter S).map (fun d=>D/d)).sum=D-D/a-D/b := by omega
  have hlen : (L.filter S).length≤L.length := List.length_filter_le ..
  have hLlen : L.length=b-a-1 := by simp [L]
  have hgroup : groupCount c (L.filter S)≤K := by
    have hsub := (List.filter_sublist (p:=S) (l:=L)).filter (fun d=>decide (d≤c))
    exact hsub.length_le.trans hK
  exact all_counts_excluded_sound D c K N L S true hL _ (by omega) (by omega) hc htarget

#print axioms excludes_count_sound
#print axioms all_counts_excluded_sound
#print axioms count_gap_interval_obstruction
end Erdos287


namespace Erdos287
/-- A certified concrete stage can be substituted without asking
the kernel to evaluate every earlier stage again. -/
theorem countTable_cons_eq (D c K N d : ℕ) (L : List ℕ) (T : CountTable)
    (h : countTable D c K N L=T) :
    countTable D c K N (d::L)=countTableStep D c K N d T := by
  rw [countTable,h]
#print axioms countTable_cons_eq
end Erdos287
