module
public import AnchorGapBits
@[expose] public section
namespace Erdos287

def lastSelection (S : Nat→Bool) (prev : Bool) : List Nat → Bool
  | [] => prev
  | d::ds => lastSelection S (S d) ds

theorem gapTailOK_append (S : Nat→Bool) (prev : Bool) (A B : List Nat) :
    gapTailOK S prev (A++B) ↔ gapTailOK S prev A ∧
      gapTailOK S (lastSelection S prev A) B := by
  induction A generalizing prev with
  | nil => simp [gapTailOK,lastSelection]
  | cons d ds ih =>
    simp only [List.cons_append,gapTailOK,lastSelection,ih]
    tauto

/-- The two boundary states compose exactly. This makes it
possible to split a long interval into blocks without relaxing
a cross-boundary gap constraint. -/
theorem gap_tail_state_append (S : Nat→Bool) (prev : Bool) (A B : List Nat) :
    lastSelection S prev (A++B)=lastSelection S (lastSelection S prev A) B := by
  induction A generalizing prev with
  | nil => rfl
  | cons d ds ih => exact ih (S d)

def blockGapBits (m D : Nat) (out : Bool) : List Nat → Nat × Nat
  | [] => (if out then 1 else 0,if out then 0 else 1)
  | d::ds =>
    let pre := blockGapBits m D out ds
    let take := rotateResidues m (D/d) pre.1
    (take ||| pre.2,take)

def boundaryBits (m D : Nat) (input output : Bool) (L : List Nat) : Nat :=
  if input then (blockGapBits m D output L).1 else (blockGapBits m D output L).2

theorem boundaryBits_cons (m D : Nat) (input output : Bool) (d : Nat) (ds : List Nat) :
    boundaryBits m D input output (d::ds) =
    let take := rotateResidues m (D/d) (boundaryBits m D true output ds)
    if input then take ||| boundaryBits m D false output ds else take := by
  cases input <;> rfl

theorem boundaryBits_complete (m D : Nat) (hm : 0<m) (S : Nat→Bool)
    (input : Bool) (L : List Nat) (h : gapTailOK S input L) :
    (boundaryBits m D input (lastSelection S input L) L).testBit
      (((L.filter S).map (fun d=>D/d)).sum%m)=true := by
  induction L generalizing input with
  | nil => cases input <;> simp [boundaryBits,blockGapBits,lastSelection,Nat.testBit_zero]
  | cons d ds ih =>
    change (input=true ∨ S d=true) ∧ gapTailOK S (S d) ds at h
    cases hd : S d with
    | false =>
      have hp : input=true := h.1.resolve_right (by simp [hd])
      have hb := ih false (by simpa [hd] using h.2)
      simp only [List.filter_cons,hd,Bool.false_eq_true,ite_false,boundaryBits_cons,hp,ite_true,lastSelection,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr hb
    | true =>
      have hb := ih true (by simpa [hd] using h.2)
      have hh := rotateResidues_complete m (D/d) _ _ hm (Nat.mod_lt _ hm) hb
      rw [Nat.add_mod_mod] at hh
      simp only [List.filter_cons,hd,ite_true,List.map_cons,List.sum_cons,boundaryBits_cons,lastSelection]
      cases input
      · exact hh
      · simp only [ite_true,Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl hh

#print axioms gapTailOK_append
#print axioms gap_tail_state_append
#print axioms boundaryBits_complete
end Erdos287

namespace Erdos287
/-- Circular subset-sum convolution of two bitsets. The range
contains each possible left residue exactly once. -/
def composeBits (m X Y : Nat) : Nat :=
  (List.range m).foldl (fun acc r=>if X.testBit r then acc ||| rotateResidues m r Y else acc) 0

private theorem fold_or_bit_of_mem (m X Y a r z : Nat) (L : List Nat)
    (hr : r∈L) (hx : X.testBit r=true) (hy : (rotateResidues m r Y).testBit z=true) :
    ((L.foldl (fun acc t=>if X.testBit t then acc ||| rotateResidues m t Y else acc) a)).testBit z=true := by
  have keep : ∀ (L : List Nat) (b : Nat), b.testBit z=true→
      (L.foldl (fun acc t=>if X.testBit t then acc ||| rotateResidues m t Y else acc) b).testBit z=true := by
    intro L
    induction L with
    | nil => simp
    | cons d ds ih =>
      intro b hb
      apply ih
      change (if X.testBit d then b ||| rotateResidues m d Y else b).testBit z=true
      split
      · simp [Nat.testBit_or,hb]
      · exact hb
  induction L generalizing a with
  | nil => simp at hr
  | cons d ds ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hr with h|h
    · subst d
      simp only [hx,ite_true]
      exact keep ds _ (by simp [Nat.testBit_or,hy])
    · exact ih _ h

theorem composeBits_complete (m X Y r s : Nat) (hm : 0<m) (hr : r<m) (hs : s<m)
    (hx : X.testBit r=true) (hy : Y.testBit s=true) :
    (composeBits m X Y).testBit ((r+s)%m)=true := by
  unfold composeBits
  exact fold_or_bit_of_mem m X Y 0 r _ _ (List.mem_range.mpr hr) hx
    (rotateResidues_complete m r Y s hm hs hy)

def blockJoinBits (m D : Nat) (input output : Bool) (A B : List Nat) : Nat :=
  composeBits m (boundaryBits m D input false A) (boundaryBits m D false output B) |||
  composeBits m (boundaryBits m D input true A) (boundaryBits m D true output B)

theorem block_join_complete (m D : Nat) (hm : 0<m) (S : Nat→Bool)
    (input : Bool) (A B : List Nat) (h : gapTailOK S input (A++B)) :
    (blockJoinBits m D input (lastSelection S input (A++B)) A B).testBit
      ((((A++B).filter S).map (fun d=>D/d)).sum%m)=true := by
  obtain ⟨ha,hb⟩ := (gapTailOK_append S input A B).mp h
  have hA := boundaryBits_complete m D hm S input A ha
  have hB := boundaryBits_complete m D hm S (lastSelection S input A) B hb
  have hc := composeBits_complete m _ _ _ _ hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) hA hB
  rw [←Nat.add_mod] at hc
  simp only [List.filter_append,List.map_append,List.sum_append,gap_tail_state_append,
    blockJoinBits,Nat.testBit_or,Bool.or_eq_true]
  cases hmid : lastSelection S input A
  · left
    simpa [hmid] using hc
  · right
    simpa [hmid] using hc

#print axioms composeBits_complete
#print axioms block_join_complete
end Erdos287

namespace Erdos287
/-- A certificate can separately verify blocks, then join the
results by convolution while respecting the shared boundary. -/
theorem fixture31_split_exact (output : Bool) :
    blockJoinBits 1001 jointD31 true output (List.range' 7 12) (List.range' 19 13)=
      boundaryBits 1001 jointD31 true output (List.range' 7 25) := by
  cases output <;> decide +kernel

theorem fixture31_split_obstruction (output : Bool) :
    (blockJoinBits 1001 jointD31 true output (List.range' 7 12) (List.range' 19 13)).testBit 0=false := by
  cases output <;> decide +kernel

#print axioms fixture31_split_exact
#print axioms fixture31_split_obstruction
end Erdos287

namespace Erdos287
/-- When only a divisor of the full modulus is relevant to the
next block, a projected local state retains all that information. -/
theorem projected_residue_add (u v m n : Nat) (h : n∣m) :
    ((u%m+v%m)%m)%n=(u+v)%n := by
  rw [Nat.mod_mod_of_dvd _ h,Nat.add_mod,Nat.mod_mod_of_dvd _ h,Nat.mod_mod_of_dvd _ h]
  exact (Nat.add_mod u v n).symm
theorem projected_boundary_witness (m n D : Nat) (hm : 0<m) (hn : n∣m)
    (S : Nat→Bool) (input : Bool) (L : List Nat) (h : gapTailOK S input L) :
    ∃ r<m, (boundaryBits m D input (lastSelection S input L) L).testBit r=true ∧
      r%n=((L.filter S).map (fun d=>D/d)).sum%n := by
  refine ⟨((L.filter S).map (fun d=>D/d)).sum%m,Nat.mod_lt _ hm,
    boundaryBits_complete m D hm S input L h, Nat.mod_mod_of_dvd _ hn⟩

#print axioms projected_residue_add
#print axioms projected_boundary_witness
end Erdos287

namespace Erdos287
theorem split_gap_product_obstruction (A B L R : List Nat) (D a k m : Nat)
    (hD : 0<D) (hmod : m∣D) (hm : 0<m)
    (hA : ∀ d∈A,0<d ∧ d∣D)
    (hB : ∀ d∈B,0<d ∧ d∣D)
    (ho : B.Pairwise (· < ·))
    (hbound : ∀ d∈B,a≤d ∧ d<a+k)
    (hg : ∀ n,a≤n→n+1<a+k→n∈B∨n+1∈B)
    (hLR : L++R=List.range' a k)
    (hs : unitSum (A++B)=1)
    (hcheck : ∀ out : Bool, (blockJoinBits m D true out L R).testBit
      ((m-(A.map (fun d=>D/d)).sum%m)%m)=false) : False := by
  let S : Nat→Bool := fun d=>decide (d∈B)
  let U := List.range' a k
  have hU : U.Pairwise (· < ·) := List.pairwise_lt_range' (s := a) (n := k)
  have hEq : U.filter S=B := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (hU.filter _) ho
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist ho (hU.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (hbound d hd),decide_eq_true hd⟩
  have ht : gapTailOK S true (L++R) := by
    rw [hLR]
    exact gap_tail_from_edges S a k true (Or.inl rfl)
      (fun n ha hb=>by simpa [S] using hg n ha hb)
  have hr := block_join_complete m D hm S true L R ht
  have hsFilter : (L++R).filter S=B := by rw [hLR]; exact hEq
  rw [hsFilter] at hr
  have hpos : ∀ d∈A++B,0<d := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact (hA d h).1
    · exact (hB d h).1
  have hdiv : ∀ d∈A++B,d∣D := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact (hA d h).2
    · exact (hB d h).2
  have hh := unitSum_of_common_multiple (A++B) D hD hpos hdiv
  rw [hs] at hh
  have hDq : (D : Int)≠0 := by exact_mod_cast hD.ne'
  have hsum : ((A++B).map (fun d=>D/d)).sum=D := by
    have h1 : Rat.divInt 1 1=Rat.divInt (((A++B).map (fun d=>D/d)).sum : Nat) D := by simpa using hh
    have h2 := (Rat.divInt_eq_divInt_iff (by decide : (1:Int)≠0) hDq).mp h1
    have h3 : (((A++B).map (fun d=>D/d)).sum : Int) = (D:Int) := by
      simpa only [Int.one_mul,Int.mul_one] using h2.symm
    exact_mod_cast h3
  simp only [List.map_append,List.sum_append] at hsum
  have hzero : (((A.map (fun d=>D/d)).sum)+((B.map (fun d=>D/d)).sum))%m=0 := by
    rw [hsum,Nat.mod_eq_zero_of_dvd hmod]
  have htgt : ((B.map (fun d=>D/d)).sum)%m=(m-((A.map (fun d=>D/d)).sum)%m)%m := by
    rw [Nat.add_mod] at hzero
    let x := ((A.map (fun d=>D/d)).sum)%m
    let y := ((B.map (fun d=>D/d)).sum)%m
    have hx : x<m := Nat.mod_lt _ hm
    have hy : y<m := Nat.mod_lt _ hm
    change (x+y)%m=0 at hzero
    change y=(m-x)%m
    by_cases h : x=0
    · rw [h,Nat.sub_zero,Nat.mod_self]
      rw [h,Nat.zero_add,Nat.mod_eq_of_lt hy] at hzero
      exact hzero
    · rw [Nat.mod_eq_of_lt (by omega : m-x<m)]
      by_cases hxy : x+y<m
      · rw [Nat.mod_eq_of_lt hxy] at hzero
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : m≤x+y),Nat.mod_eq_of_lt (by omega : x+y-m<m)] at hzero
        omega
  rw [htgt,hcheck] at hr
  contradiction

#print axioms split_gap_product_obstruction
end Erdos287

namespace Erdos287
theorem split_fixture31 (B : List Nat) (ho : B.Pairwise (· < ·))
    (hB : ∀ d∈B,7≤d ∧ d≤31)
    (hg : ∀ n,7≤n→n<31→n∈B∨n+1∈B)
    (hs : unitSum ([5,6]++B)=1) : False := by
  apply split_gap_product_obstruction [5,6] B (List.range' 7 12) (List.range' 19 13)
    jointD31 7 25 1001 (by decide) (by decide) (by decide) (by decide)
    (fun d hd=> (show ∀ n∈Finset.Icc 7 31,0<n ∧ n∣jointD31 by decide +kernel) d (Finset.mem_Icc.mpr (hB d hd)))
    ho (fun d hd=>by have :=hB d hd; omega)
    (fun n ha hb=>hg n ha (by omega)) (by decide) hs
  intro out
  cases out <;> decide +kernel

#print axioms split_fixture31
end Erdos287
