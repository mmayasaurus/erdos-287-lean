module
public import NumeratorCompression
public import Mathlib.Data.Nat.BitIndices
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def subsetBits (xs : List Nat) : Nat :=
  xs.foldr (fun w b => b ||| (b <<< w)) 1

/-- The set of 1-bit indices of subsetBits is exactly the reachable
    integer subset numerators. -/
theorem subsetBits_correct (xs : List Nat) :
    (subsetBits xs).bitIndices.toFinset =
      xs.foldr (fun (x : Nat) (s : Finset Nat) => s∪s.image (x+·)) {0} := by
  induction xs with
  | nil => simp [subsetBits]
  | cons a xs ih =>
    ext n
    simp only [subsetBits,List.foldr_cons,List.mem_toFinset,Nat.mem_bitIndices,
      Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Finset.mem_union,Finset.mem_image]
    have hmem : ∀ n, (subsetBits xs).testBit n ↔ n∈xs.foldr (fun (x : Nat) (s : Finset Nat) => s∪s.image (x+·)) {0} := by
      intro n
      rw [← ih]
      simp only [List.mem_toFinset,Nat.mem_bitIndices]
    change ((subsetBits xs).testBit n = true ∨
      (a≤n ∧ (subsetBits xs).testBit (n-a) = true)) ↔ _
    rw [hmem n,hmem (n-a)]
    constructor
    · rintro (h|⟨h1,h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n-a,h2,by omega⟩
    · rintro (h|⟨m,hm,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by omega,by simpa using hm⟩

def smoothRowFast (K : Nat) : List Nat :=
  ([1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,81,96,108,128,144,162,192]:List Nat).filter (·≤K)
def smoothWeightFast (K : Nat) : Nat := (smoothRowFast K).foldr Nat.lcm 1
def bitCountBounded (b n : Nat) : Nat :=
  (List.range n).foldl (fun x i=>x+(if b.testBit i then 1 else 0)) 0
def rowBitCount (K : Nat) : Nat :=
  let ws := (smoothRowFast K).map (fun d=>smoothWeightFast K/d)
  bitCountBounded (subsetBits ws) (ws.sum+1)

theorem row_6 : rowBitCount 6=26 := by decide +kernel
theorem row_8 : rowBitCount 8=52 := by decide +kernel
theorem row_9 : rowBitCount 9=104 := by decide +kernel
theorem row_12 : rowBitCount 12=116 := by decide +kernel

-- theorem row_32 pending

theorem foldr_mem_sum_le (xs : List Nat) :
    ∀ j∈xs.foldr (fun (x : Nat) (s : Finset Nat)=>s∪s.image (x+·)) {0}, j≤xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro j hj
    simp only [List.foldr_cons,Finset.mem_union,Finset.mem_image,List.sum_cons] at hj ⊢
    rcases hj with h|⟨k,hk,rfl⟩
    · have := ih j h
      omega
    · have := ih k hk
      omega

theorem bitCountBounded_eq_card (b n : Nat) :
    bitCountBounded b n = ((Finset.range n).filter (fun j=>b.testBit j)).card := by
  unfold bitCountBounded
  have h : ∀ (xs : List Nat) (z : Nat),
      xs.foldl (fun x i=>x+(if b.testBit i then 1 else 0)) z =
      z+(xs.filter (fun j=>b.testBit j)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro z
      rw [List.foldl_cons,ih,List.filter_cons]
      cases ha : b.testBit a <;> simp; omega
  rw [h,Nat.zero_add]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext j
  simp

theorem subsetBits_count (xs : List Nat) :
    bitCountBounded (subsetBits xs) (xs.sum+1) =
    (xs.foldr (fun (x : Nat) (s : Finset Nat)=>s∪s.image (x+·)) {0}).card := by
  rw [bitCountBounded_eq_card]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  have he : (subsetBits xs).testBit j = true ↔
      j∈xs.foldr (fun (x : Nat) (s : Finset Nat)=>s∪s.image (x+·)) {0} := by
    rw [← subsetBits_correct]
    simp
  rw [he]
  constructor
  · exact And.right
  · intro h
    exact ⟨by have := foldr_mem_sum_le xs j h;omega,h⟩

theorem rowBitCount_eq (K : Nat)
    (hn : (smoothRowFast K).Nodup) :
    rowBitCount K=(possibleSums (smoothRowFast K).toFinset (fun d=>smoothWeightFast K/d)).card := by
  rw [rowBitCount,subsetBits_count]
  congr 1
  -- Fold the weights, keeping a sum set over all selected cofactors.
  generalize smoothWeightFast K = A
  generalize smoothRowFast K = xs at hn ⊢
  induction xs with
  | nil => simp [possibleSums]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.foldr_cons,ih ht,List.toFinset_cons]
    ext n
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨s,Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert _ _)),rfl⟩
      · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hm
        have hsub := Finset.mem_powerset.mp hs
        have hna : a∉s := fun h=>ha (List.mem_toFinset.mp (hsub h))
        refine Finset.mem_image.mpr ⟨insert a s,Finset.mem_powerset.mpr (Finset.insert_subset_insert a hsub),?_⟩
        rw [Finset.sum_insert hna]
    · intro h
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      have hsub := Finset.mem_powerset.mp hs
      by_cases h : a∈s
      · apply Finset.mem_union_right
        let b := s.erase a
        have hb : b⊆xs.toFinset := by
          intro d hd
          have hd' := Finset.mem_erase.mp hd
          have hz := hsub hd'.2
          exact (Finset.mem_insert.mp hz).resolve_left hd'.1
        have hna : a∉b := Finset.notMem_erase _ _
        have he : insert a b=s := Finset.insert_erase h
        refine Finset.mem_image.mpr ⟨∑ j∈b,A/j,Finset.mem_image.mpr ⟨b,Finset.mem_powerset.mpr hb,rfl⟩,?_⟩
        rw [←he,Finset.sum_insert hna]
      · apply Finset.mem_union_left
        have hb : s⊆xs.toFinset := by
          intro d hd
          rcases Finset.mem_insert.mp (hsub hd) with he|he
          · exact (h (he▸hd)).elim
          · exact he
        exact Finset.mem_image.mpr ⟨s,Finset.mem_powerset.mpr hb,rfl⟩

theorem smoothRow_nodup (K : Nat) : (smoothRowFast K).Nodup := by
  unfold smoothRowFast
  apply List.Nodup.filter
  decide

theorem row_6_kernel : (possibleSums (smoothRowFast 6).toFinset (fun d => smoothWeightFast 6/d)).card=26 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_6

theorem row_16 : rowBitCount 16=232 := by decide +kernel
theorem row_18 : rowBitCount 18=356 := by decide +kernel
theorem row_24 : rowBitCount 24=374 := by decide +kernel
theorem row_27 : rowBitCount 27=748 := by decide +kernel
theorem row_32 : rowBitCount 32=1496 := by decide +kernel
theorem row_36 : rowBitCount 36=1544 := by decide +kernel
theorem row_48 : rowBitCount 48=1580 := by decide +kernel
theorem row_54 : rowBitCount 54=2386 := by decide +kernel
theorem row_64 : rowBitCount 64=4772 := by decide +kernel
theorem row_72 : rowBitCount 72=4844 := by decide +kernel
theorem row_81 : rowBitCount 81=9688 := by decide +kernel
theorem row_96 : rowBitCount 96=9796 := by decide +kernel
theorem row_108 : rowBitCount 108=9892 := by decide +kernel
theorem row_128 : rowBitCount 128=19784 := by decide +kernel
theorem row_144 : rowBitCount 144=19928 := by decide +kernel
theorem row_162 : rowBitCount 162=29956 := by decide +kernel
theorem row_8_kernel : (possibleSums (smoothRowFast 8).toFinset (fun d => smoothWeightFast 8/d)).card=52 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_8
theorem row_9_kernel : (possibleSums (smoothRowFast 9).toFinset (fun d => smoothWeightFast 9/d)).card=104 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_9
theorem row_12_kernel : (possibleSums (smoothRowFast 12).toFinset (fun d => smoothWeightFast 12/d)).card=116 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_12
theorem row_16_kernel : (possibleSums (smoothRowFast 16).toFinset (fun d => smoothWeightFast 16/d)).card=232 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_16
theorem row_18_kernel : (possibleSums (smoothRowFast 18).toFinset (fun d => smoothWeightFast 18/d)).card=356 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_18
theorem row_24_kernel : (possibleSums (smoothRowFast 24).toFinset (fun d => smoothWeightFast 24/d)).card=374 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_24
theorem row_27_kernel : (possibleSums (smoothRowFast 27).toFinset (fun d => smoothWeightFast 27/d)).card=748 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_27
theorem row_32_kernel : (possibleSums (smoothRowFast 32).toFinset (fun d => smoothWeightFast 32/d)).card=1496 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_32
theorem row_36_kernel : (possibleSums (smoothRowFast 36).toFinset (fun d => smoothWeightFast 36/d)).card=1544 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_36
theorem row_48_kernel : (possibleSums (smoothRowFast 48).toFinset (fun d => smoothWeightFast 48/d)).card=1580 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_48
theorem row_54_kernel : (possibleSums (smoothRowFast 54).toFinset (fun d => smoothWeightFast 54/d)).card=2386 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_54
theorem row_64_kernel : (possibleSums (smoothRowFast 64).toFinset (fun d => smoothWeightFast 64/d)).card=4772 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_64
theorem row_72_kernel : (possibleSums (smoothRowFast 72).toFinset (fun d => smoothWeightFast 72/d)).card=4844 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_72
theorem row_81_kernel : (possibleSums (smoothRowFast 81).toFinset (fun d => smoothWeightFast 81/d)).card=9688 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_81
theorem row_96_kernel : (possibleSums (smoothRowFast 96).toFinset (fun d => smoothWeightFast 96/d)).card=9796 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_96
theorem row_108_kernel : (possibleSums (smoothRowFast 108).toFinset (fun d => smoothWeightFast 108/d)).card=9892 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_108
theorem row_128_kernel : (possibleSums (smoothRowFast 128).toFinset (fun d => smoothWeightFast 128/d)).card=19784 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_128
theorem row_144_kernel : (possibleSums (smoothRowFast 144).toFinset (fun d => smoothWeightFast 144/d)).card=19928 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_144
theorem row_162_kernel : (possibleSums (smoothRowFast 162).toFinset (fun d => smoothWeightFast 162/d)).card=29956 := by
  rw [← rowBitCount_eq _ (smoothRow_nodup _)]
  exact row_162
#print axioms row_162_kernel
#print axioms row_162
#print axioms row_54
#print axioms row_6_kernel
#print axioms rowBitCount_eq
#print axioms subsetBits_count
#print axioms subsetBits_correct
end Erdos287
