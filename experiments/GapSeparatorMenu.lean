module
public import BoundaryGridCarry
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Cross-boundary contacts, with each edge directed from processed
side U to unprocessed side V. A selected-side mask must cover every edge. -/
def contactValid (E : Finset (ℕ×ℕ)) (S T : Finset ℕ) : Prop :=
  ∀ e∈E,e.1∈S∨e.2∈T

instance contactValidDecidable (E : Finset (ℕ×ℕ)) (S T : Finset ℕ) : Decidable (contactValid E S T) := by
  unfold contactValid
  infer_instance

def contactForced (E : Finset (ℕ×ℕ)) (S : Finset ℕ) : Finset ℕ :=
  (E.filter (fun e=>e.1∉S)).image Prod.snd

theorem contact_forced_iff (E : Finset (ℕ×ℕ)) (S T : Finset ℕ) :
    contactValid E S T ↔ contactForced E S⊆T := by
  constructor
  · intro h d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    have hf := Finset.mem_filter.mp he
    exact (h e hf.1).resolve_left hf.2
  · intro h e he
    by_cases hs : e.1∈S
    · exact Or.inl hs
    · exact Or.inr (h (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hs⟩,rfl⟩))

/-- Mass-and-mask separator: each local choice is represented by its
exact numerator and only the forced boundary mask. -/
def separatorJoin (G : ℕ) (X Y : List (ℕ×Finset ℕ)) : Prop :=
  ∃ x∈X,∃ y∈Y,x.1+y.1=G∧x.2⊆y.2


theorem separator_join_exact (G : ℕ) (E : Finset (ℕ×ℕ))
    (X Y : List (ℕ×Finset ℕ)) :
    separatorJoin G (X.map (fun x=>(x.1,contactForced E x.2))) Y ↔
      ∃ x∈X,∃ y∈Y,x.1+y.1=G∧contactValid E x.2 y.2 := by
  unfold separatorJoin
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact ⟨v,hv,y,hy,h.1,(contact_forced_iff E v.2 y.2).mpr h.2⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨(x.1,contactForced E x.2),List.mem_map.mpr ⟨x,hx,rfl⟩,
      y,hy,h.1,(contact_forced_iff E x.2 y.2).mp h.2⟩

/-- A weaker forced mask dominates a stronger one at the same mass.
Discarding the stronger mask cannot change compatibility. -/
theorem mask_dominates (F H M : Finset ℕ) (h : F⊆H) (hm : H⊆M) : F⊆M :=
  h.trans hm

def separatorSearch (G : ℕ) (X Y : List (ℕ×Finset ℕ)) : Bool :=
  X.any (fun x=>
    if x.1≤G then Y.any (fun y=> decide (y.1=G-x.1∧x.2⊆y.2)) else false)

theorem separatorSearch_correct (G : ℕ) (X Y : List (ℕ×Finset ℕ)) :
    separatorSearch G X Y=true ↔ separatorJoin G X Y := by
  unfold separatorSearch separatorJoin
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x,hx,h⟩
    split at h
    next hxG =>
      obtain ⟨y,hy,hh⟩ := List.any_eq_true.mp h
      have h' := of_decide_eq_true hh
      exact ⟨x,hx,y,hy,by omega,h'.2⟩
    next=>simp at h
  · rintro ⟨x,hx,y,hy,he,hs⟩
    refine ⟨x,hx,?_⟩
    have hxG : x.1≤G := by omega
    simp only [hxG,if_true]
    exact List.any_eq_true.mpr ⟨y,hy,decide_eq_true ⟨by omega,hs⟩⟩

#print axioms contact_forced_iff
#print axioms separator_join_exact
#print axioms mask_dominates
#print axioms separatorSearch_correct
end Erdos287

namespace Erdos287
/-- A bucket stores only boundary masks with the required exact numerator.
The Boolean superset query is the exact compatibility test. -/
def massBucket (k : ℕ) (Y : List (ℕ×Finset ℕ)) : List (Finset ℕ) :=
  (Y.filter (fun y=>y.1=k)).map Prod.snd
def supersetPossible (F : Finset ℕ) (B : List (Finset ℕ)) : Bool :=
  B.any (fun M=>decide (F⊆M))

theorem supersetPossible_correct (F : Finset ℕ) (B : List (Finset ℕ)) :
    supersetPossible F B=true ↔ ∃ M∈B,F⊆M := by
  simp [supersetPossible,List.any_eq_true]

/-- Exact superset transform can be calculated recursively over bits:
if a bit is not required, either value is allowed; if required,
only masks containing it survive. This formula implements one
step of a boundary Boolean transform. -/
theorem superset_split (F : Finset ℕ) (B : List (Finset ℕ)) (i : ℕ) :
    supersetPossible F B =
      (supersetPossible F (B.filter (fun M=>i∈M)) ||
       supersetPossible F (B.filter (fun M=>i∉M))) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,supersetPossible_correct,supersetPossible_correct,supersetPossible_correct]
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨M,hM,hF⟩
    by_cases hi : i∈M
    · exact Or.inl ⟨M,⟨hM,hi⟩,hF⟩
    · exact Or.inr ⟨M,⟨hM,hi⟩,hF⟩
  · rintro (⟨M,hM,hF⟩|⟨M,hM,hF⟩)
    · exact ⟨M,hM.1,hF⟩
    · exact ⟨M,hM.1,hF⟩

theorem required_bit_prune (F : Finset ℕ) (B : List (Finset ℕ)) (i : ℕ)
    (hi : i∈F) :
    supersetPossible F B = supersetPossible F (B.filter (fun M=>i∈M)) := by
  apply Bool.eq_iff_iff.mpr
  rw [supersetPossible_correct,supersetPossible_correct]
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨M,hM,hF⟩
    exact ⟨M,⟨hM,hF hi⟩,hF⟩
  · rintro ⟨M,hM,hF⟩
    exact ⟨M,hM.1,hF⟩

theorem massBucket_correct (k : ℕ) (Y : List (ℕ×Finset ℕ)) (M : Finset ℕ) :
    M∈massBucket k Y ↔ (k,M)∈Y := by
  unfold massBucket
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have hf := List.mem_filter.mp hy
    have hk : y.1=k := by simpa using hf.2
    have hpair : y=(k,M) := Prod.ext hk he
    rw [hpair] at hf
    exact hf.1
  · intro h
    exact List.mem_map.mpr ⟨(k,M),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

def bucketSeparator (G : ℕ) (X Y : List (ℕ×Finset ℕ)) : Bool :=
  X.any (fun x=> if x.1≤G then supersetPossible x.2 (massBucket (G-x.1) Y) else false)

theorem bucketSeparator_exact (G : ℕ) (X Y : List (ℕ×Finset ℕ)) :
    bucketSeparator G X Y=true ↔ separatorJoin G X Y := by
  unfold bucketSeparator separatorJoin
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x,hx,h⟩
    split at h
    next hxG =>
      obtain ⟨M,hM,hF⟩ := (supersetPossible_correct _ _).mp h
      exact ⟨x,hx,(G-x.1,M),(massBucket_correct _ _ _).mp hM,by omega,hF⟩
    next=>simp at h
  · rintro ⟨x,hx,y,hy,he,hF⟩
    refine ⟨x,hx,?_⟩
    have hxG : x.1≤G := by omega
    simp only [hxG,if_true]
    apply (supersetPossible_correct _ _).mpr
    refine ⟨y.2,(massBucket_correct _ _ _).mpr ?_,hF⟩
    have hk : G-x.1=y.1 := by omega
    simpa [hk] using hy

#print axioms supersetPossible_correct
#print axioms superset_split
#print axioms required_bit_prune
#print axioms bucketSeparator_exact
end Erdos287

namespace Erdos287
/-- Generic cut states: exact numerator, selected boundary sites. -/
abbrev CutMaskState := ℕ × Finset ℕ

def contactJoin (A B C : ℕ) (E : Finset (ℕ×ℕ)) (K : Finset ℕ)
    (X Y : List CutMaskState) : List CutMaskState :=
  ((X.flatMap (fun x=>Y.map (fun y=>(x,y)))).filter
      (fun xy=>decide (contactValid E xy.1.2 xy.2.2) &&
        decide ((C*(B*xy.1.1+A*xy.2.1))%(A*B)=0))).map
      (fun xy=>((C*(B*xy.1.1+A*xy.2.1))/(A*B), (xy.1.2∪xy.2.2)∩K))

/-- Local join checks both exact rational arithmetic and all crossing
gap contacts, then forgets bits outside the retained boundary. -/
theorem contactJoin_exact (A B C : ℕ) (E : Finset (ℕ×ℕ)) (K : Finset ℕ)
    (X Y : List CutMaskState) (z : CutMaskState) (hA : 0<A) (hB : 0<B) :
    z∈contactJoin A B C E K X Y ↔
      ∃ x∈X,∃ y∈Y, contactValid E x.2 y.2 ∧
        A*B*z.1=C*(B*x.1+A*y.1) ∧ z.2=(x.2∪y.2)∩K := by
  classical
  unfold contactJoin
  constructor
  · intro h
    obtain ⟨xy,hxy,hz⟩ := List.mem_map.mp h
    have hf := List.mem_filter.mp hxy
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hf.1
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hv
    subst xy
    have hc : contactValid E x.2 y.2 ∧ (C*(B*x.1+A*y.1))%(A*B)=0 := by simpa using hf.2
    have hd : A*B∣C*(B*x.1+A*y.1) := Nat.dvd_of_mod_eq_zero hc.2
    refine ⟨x,hx,y,hy,hc.1,?_,?_⟩
    · rw [←hz]; exact Nat.mul_div_cancel' hd
    · rw [←hz]
  · rintro ⟨x,hx,y,hy,hc,he,hk⟩
    have hd : A*B∣C*(B*x.1+A*y.1) := ⟨z.1,he.symm⟩
    apply List.mem_map.mpr
    refine ⟨(x,y),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩,?_⟩
    · simp [hc,Nat.mod_eq_zero_of_dvd hd]
    · apply Prod.ext
      · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hB)
        rw [Nat.mul_div_cancel' hd,he]
      · exact hk.symm
#print axioms contactJoin_exact
end Erdos287

namespace Erdos287
/-- Incremental boundary state: an omitted processed site forces any
still-unprocessed neighboring sites to be retained. -/
def gapMaskStep (d : ℕ) (N M : Finset ℕ) (x : Bool) : Option (Finset ℕ) :=
  if !x && decide (d∈M) then none
  else some ((M.erase d)∪(if x then ∅ else N))

theorem gapMaskStep_keep (d : ℕ) (N M : Finset ℕ) :
    gapMaskStep d N M true=some (M.erase d) := by simp [gapMaskStep]
theorem gapMaskStep_omit (d : ℕ) (N M : Finset ℕ) (h : d∉M) :
    gapMaskStep d N M false=some ((M.erase d)∪N) := by simp [gapMaskStep,h]
theorem gapMaskStep_reject (d : ℕ) (N M : Finset ℕ) (h : d∈M) :
    gapMaskStep d N M false=none := by simp [gapMaskStep,h]

/-- A single-site transition combines exact boundary-grid mass and
future requirements.  This avoids representing already-processed bits. -/
def oneSiteCarry (A B d : ℕ) (N : Finset ℕ) (force : Bool)
    (S : List CutMaskState) : List CutMaskState :=
  (S.flatMap (fun s=>[false,true].filterMap (fun x=>
    if force && !x then none else
    match gapMaskStep d N s.2 x with
    | none=>none
    | some M =>
        let n := B*(d*s.1 + if x then A else 0)
        if n%(A*d)=0 ∧ n/(A*d)≤B then some (n/(A*d),M) else none))).eraseDups

theorem oneSiteCarry_mem (A B d : ℕ) (N : Finset ℕ) (force : Bool)
    (S : List CutMaskState) (z : CutMaskState) (hA : 0<A) (hd : 0<d) :
    z∈oneSiteCarry A B d N force S ↔
      ∃ s∈S, ∃ x : Bool, (force=true→x=true) ∧
       gapMaskStep d N s.2 x=some z.2 ∧
       A*d*z.1=B*(d*s.1+if x then A else 0) ∧ z.1≤B := by
  unfold oneSiteCarry
  simp only [List.mem_eraseDups,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,x,_,he⟩
    by_cases hf : (force && !x)=true
    · simp [hf] at he
    · cases hg : gapMaskStep d N s.2 x with
      | none=>simp [hf,hg] at he
      | some M=>
        have hn : (B*(d*s.1+if x then A else 0))%(A*d)=0 ∧
            (B*(d*s.1+if x then A else 0))/(A*d)≤B := by
          by_contra hh
          simp [hf,hg,hh] at he
        have hpair : ((B*(d*s.1+if x then A else 0))/(A*d),M)=z := by
          simpa [hf,hg,hn] using he
        have hdiv : A*d∣B*(d*s.1+if x then A else 0) :=
          Nat.dvd_of_mod_eq_zero hn.1
        refine ⟨s,hs,x,?_,?_,?_,?_⟩
        · intro h;cases x <;> simp_all
        · rw [←hpair];exact hg
        · rw [←hpair];exact Nat.mul_div_cancel' hdiv
        · rw [←hpair];exact hn.2
  · rintro ⟨s,hs,x,hforce,hmask,hmass,hbound⟩
    refine ⟨s,hs,x,by cases x <;> simp,?_⟩
    have hf : (force && !x)=false := by cases force <;> cases x <;> simp_all
    simp only [hf,if_false,hmask]
    have hdiv : A*d∣B*(d*s.1+if x then A else 0) := ⟨z.1,hmass.symm⟩
    have hq : B*(d*s.1+if x then A else 0)/(A*d)=z.1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hd)
      rw [Nat.mul_div_cancel' hdiv,hmass]
    simp [Nat.mod_eq_zero_of_dvd hdiv,hq,hbound]
#print axioms gapMaskStep_keep
#print axioms gapMaskStep_omit
#print axioms gapMaskStep_reject
#print axioms oneSiteCarry_mem
end Erdos287
