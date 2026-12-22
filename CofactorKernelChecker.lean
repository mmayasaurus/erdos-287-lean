module

public import KernelMergeSort

@[expose] public section

namespace Erdos287

def mergeDisjointFuel : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | _, _, [] => true
  | 0, _, _ => false
  | n+1, a::as, b::bs =>
    if a < b then mergeDisjointFuel n as (b::bs)
    else if b < a then mergeDisjointFuel n (a::as) bs
    else false

def mergeDisjoint (xs ys : List Nat) : Bool :=
  mergeDisjointFuel (xs.length + ys.length) xs ys

theorem mergeDisjoint_unfold (a b : Nat) (as bs : List Nat) :
    mergeDisjoint (a::as) (b::bs) =
    (if a < b then mergeDisjoint as (b::bs)
    else if b < a then mergeDisjoint (a::as) bs else false) := by
  unfold mergeDisjoint
  simp only [List.length_cons]
  rw [show as.length+1+(bs.length+1) = as.length+(bs.length+1)+1 by omega]
  rw [mergeDisjointFuel]
  rw [show as.length+1+bs.length = as.length+(bs.length+1) by omega]

theorem mergeDisjoint_sound (xs ys : List Nat)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·))
    (h : mergeDisjoint xs ys = true) :
    ∀ x ∈ xs, x ∉ ys := by
  cases xs with
  | nil => simp
  | cons a as =>
    cases ys with
    | nil => simp
    | cons b bs =>
      rw [mergeDisjoint_unfold] at h
      split at h
      next hab =>
        have ih := mergeDisjoint_sound as (b::bs) (List.pairwise_cons.mp hx).2 hy h
        intro x hm hn
        rcases List.mem_cons.mp hm with rfl | hm
        · rcases List.mem_cons.mp hn with e | hn
          · omega
          · have := (List.pairwise_cons.mp hy).1 _ hn
            omega
        · exact ih x hm hn
      next hab =>
        split at h
        next hba =>
          have ih := mergeDisjoint_sound (a::as) bs hx (List.pairwise_cons.mp hy).2 h
          intro x hm hn
          rcases List.mem_cons.mp hn with rfl | hn
          · rcases List.mem_cons.mp hm with e | hm
            · omega
            · have := (List.pairwise_cons.mp hx).1 _ hm
              omega
          · exact ih x hm hn
        next => contradiction
termination_by xs.length + ys.length

def orderedCheck : List Nat → Bool
  | a::b::xs => decide (a ≤ b) && orderedCheck (b::xs)
  | _ => true

theorem orderedCheck_sound (xs : List Nat) (h : orderedCheck xs = true) :
    xs.Pairwise (· ≤ ·) := by
  match xs with
  | [] => simp
  | [a] => simp
  | a::b::xs =>
    simp only [orderedCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have hb := orderedCheck_sound (b::xs) h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,hb⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 ((List.pairwise_cons.mp hb).1 x hx)

def sortedDisjoint (xs ys : List Nat) : Bool :=
  let as := kernelSort 24 xs
  let bs := kernelSort 24 ys
  orderedCheck as && orderedCheck bs && mergeDisjoint as bs

theorem sortedDisjoint_sound (xs ys : List Nat) (h : sortedDisjoint xs ys = true) :
    ∀ x ∈ xs, x ∉ ys := by
  simp only [sortedDisjoint,Bool.and_eq_true] at h
  intro x hx hy
  exact mergeDisjoint_sound _ _ (orderedCheck_sound _ h.1.1) (orderedCheck_sound _ h.1.2)
    h.2 x ((mem_kernelSort _ _ _).mpr hx) ((mem_kernelSort _ _ _).mpr hy)

#print axioms sortedDisjoint_sound
def cofactorSplitCheck (p A : Nat) (left right : List Nat) : Bool :=
  let ls := markedResidues p (left.map (fun k => A/k))
  let rs := markedResidues p (right.map (fun k => A/k))
  let allL := ls.map (fun u => (p-u.2)%p)
  let nonemptyL := (ls.filter Prod.fst).map (fun u => (p-u.2)%p)
  let allR := rs.map Prod.snd
  let nonemptyR := (rs.filter Prod.fst).map Prod.snd
  sortedDisjoint allL nonemptyR && sortedDisjoint nonemptyL allR

theorem cofactorSplitCheck_sound (p A c : Nat) (left right : List Nat)
    (hp : 0 < p) (h : cofactorSplitCheck p A left right = true) :
    ∀ ks ∈ choices (left++right), p ∣ (ks.map (fun k => A/k)).sum → c ∉ ks := by
  apply split_residue_excludes_complement p A c left right hp
  unfold cofactorSplitCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  intro u hu
  constructor
  · intro hv
    exact sortedDisjoint_sound _ _ h1 _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
      (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hv,rfl⟩,rfl⟩)
  · intro hb hv
    exact sortedDisjoint_sound _ _ h2 _
      (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,hb⟩,rfl⟩)
      (List.mem_map.mpr ⟨_,hv,rfl⟩)


theorem split_large_regression :
    cofactorSplitCheck 152071889 232792560 [1,2,3,4,5,6,7,8,9,10] [11,12,13,14,15,16,17,18,19,20,21] = true := by
  decide +kernel

#print axioms cofactorSplitCheck_sound
#print axioms split_large_regression
end Erdos287
