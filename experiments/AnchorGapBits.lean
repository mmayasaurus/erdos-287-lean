module
public import AnchorJointDP
@[expose] public section
namespace Erdos287

def anchoredGapBitPair (m D : Nat) : List Nat → Nat × Nat
  | [] => (1,1)
  | d::ds =>
    let pre := anchoredGapBitPair m D ds
    let take := rotateResidues m (D/d) pre.1
    (take ||| pre.2,take)

def anchoredGapBits (m D : Nat) (prev : Bool) (L : List Nat) : Nat :=
  if prev then (anchoredGapBitPair m D L).1 else (anchoredGapBitPair m D L).2

theorem anchoredGapBits_cons (m D : Nat) (prev : Bool) (d : Nat) (ds : List Nat) :
    anchoredGapBits m D prev (d::ds) =
    let take := rotateResidues m (D/d) (anchoredGapBits m D true ds)
    if prev then take ||| anchoredGapBits m D false ds else take := by
  cases prev <;> rfl

theorem anchoredGapBits_complete (m D : Nat) (hm : 0<m) (S : Nat→Bool)
    (prev : Bool) (L : List Nat) (h : gapTailOK S prev L) :
    (anchoredGapBits m D prev L).testBit (((L.filter S).map (fun d=>D/d)).sum%m)=true := by
  induction L generalizing prev with
  | nil => cases prev <;> simp [anchoredGapBits,anchoredGapBitPair,Nat.testBit_zero]
  | cons d ds ih =>
    change (prev=true ∨ S d=true) ∧ gapTailOK S (S d) ds at h
    cases hs : S d with
    | false =>
      have hp : prev=true := h.1.resolve_right (by simp [hs])
      have hb := ih false (by simpa [hs] using h.2)
      simp only [List.filter_cons,hs,Bool.false_eq_true,ite_false,anchoredGapBits_cons,hp,ite_true,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr hb
    | true =>
      have hb := ih true (by simpa [hs] using h.2)
      have hh := rotateResidues_complete m (D/d) _ _ hm (Nat.mod_lt _ hm) hb
      rw [Nat.add_mod_mod] at hh
      simp only [List.filter_cons,hs,ite_true,List.map_cons,List.sum_cons,anchoredGapBits_cons]
      cases prev
      · exact hh
      · simp only [ite_true,Nat.testBit_or,Bool.or_eq_true]; exact Or.inl hh

#print axioms anchoredGapBits_complete
end Erdos287

namespace Erdos287
theorem gap_bits_fixture31 :
    (anchoredGapBits 1001 jointD31 true (List.range' 7 25)).testBit 0=false ∧
    (anchoredGapBits 77 jointD31 true (List.range' 7 25)).testBit 0=true ∧
    (anchoredGapBits 91 jointD31 true (List.range' 7 25)).testBit 0=true ∧
    (anchoredGapBits 143 jointD31 true (List.range' 7 25)).testBit 0=true := by decide +kernel
#print axioms gap_bits_fixture31
end Erdos287

namespace Erdos287
theorem anchored_gap_bit_product_obstruction (A B : List Nat) (D a k m : Nat)
    (hD : 0<D) (hmod : m∣D)
    (hA : ∀ d∈A,0<d ∧ d∣D)
    (hB : ∀ d∈B,0<d ∧ d∣D)
    (ho : B.Pairwise (· < ·))
    (hbound : ∀ d∈B,a≤d ∧ d<a+k)
    (hg : ∀ n,a≤n→n+1<a+k→n∈B∨n+1∈B)
    (hs : unitSum (A++B)=1)
    (hm : 0<m)
    (hcheck : (anchoredGapBits m D true (List.range' a k)).testBit
      ((m-(A.map (fun d=>D/d)).sum%m)%m)=false) : False := by
  let S : Nat→Bool := fun d=>decide (d∈B)
  let L := List.range' a k
  have hL : L.Pairwise (· < ·) := List.pairwise_lt_range' (s := a) (n := k)
  have hEq : L.filter S=B := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (hL.filter _) ho
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist ho (hL.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (hbound d hd),decide_eq_true hd⟩
  have ht : gapTailOK S true L := gap_tail_from_edges S a k true (Or.inl rfl)
    (fun n ha hb=>by simpa [S] using hg n ha hb)
  have hr := anchoredGapBits_complete m D hm S true L ht
  rw [hEq] at hr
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
  have hDq : (D:Int)≠0 := by exact_mod_cast hD.ne'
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

#print axioms anchored_gap_bit_product_obstruction
end Erdos287
