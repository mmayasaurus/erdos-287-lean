module
public import Mathlib.Tactic
public import AnchorJointDP
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def carryQ (C : ℕ) (W : List ℕ) : ℕ :=
  (W.map (fun w=>w/C)).sum
def carryR (C : ℕ) (W : List ℕ) : ℕ :=
  (W.map (fun w=>w%C)).sum

theorem carry_round_decompose (C : ℕ) (W : List ℕ) :
    C*carryQ C W+carryR C W=W.sum := by
  induction W with
  | nil => simp [carryQ,carryR]
  | cons w W ih =>
    unfold carryQ carryR at *
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    have h := Nat.mod_add_div w C
    omega

/-- Quotient and remainder totals of an exact integer target have
one common nonnegative carry, not independent choices. -/
theorem carry_round_target (C D : ℕ) (W : List ℕ)
    (hC : 0<C) (hW : W.sum=D) :
    ∃ k : ℕ, carryQ C W+k=D/C ∧ carryR C W=D%C+C*k := by
  have h := carry_round_decompose C W
  rw [hW] at h
  have hq : carryQ C W≤D/C := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [Nat.mul_comm]
    omega
  let k := D/C-carryQ C W
  have hk : carryQ C W+k=D/C := by dsimp [k]; omega
  have hd := Nat.mod_add_div D C
  refine ⟨k,hk,?_⟩
  have hmul := congrArg (fun x : ℕ=> C*x) hk
  rw [Nat.mul_add] at hmul
  omega

/-- A signed linear functional of quotient and remainder sums is
a sound exact exclusion certificate, checked for every carry. -/
theorem carry_round_exclusion (C D : ℕ) (W : List ℕ)
    (hC : 0<C)
    (hqlo qhi rhi : ℕ)
    (hql : hqlo≤carryQ C W) (hqh : carryQ C W≤qhi)
    (hrh : carryR C W≤rhi)
    (cert : ∀ k : ℕ, hqlo+k≤D/C → D/C≤qhi+k →
      D%C+C*k≤rhi →
      ∃ x y : ℤ, 
        x*(carryQ C W:ℤ)+y*(carryR C W:ℤ) <
        x*((D/C:ℕ):ℤ)-x*(k:ℤ)+y*((D%C+C*k:ℕ):ℤ)) :
    W.sum≠D := by
  intro hs
  obtain ⟨k,hk,hr⟩ := carry_round_target C D W hC hs
  obtain ⟨x,y,hxy⟩ := cert k (by omega) (by omega) (by omega)
  have hki : (carryQ C W:ℤ)+(k:ℤ)=(D/C:ℕ) := by exact_mod_cast hk
  have hri : (carryR C W:ℤ)=(D%C+C*k:ℕ) := by exact_mod_cast hr
  rw [←hri,←hki] at hxy
  nlinarith

#print axioms carry_round_decompose
#print axioms carry_round_target
#print axioms carry_round_exclusion
end Erdos287

namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A two-state DP for the maximum signed linear weight among
paths with no adjacent omissions. The final site is selected
when an additional last-site requirement is encoded by weights
or treated explicitly as a fixed contribution. -/
def signedGapMax (w : ℕ→ℤ) : List ℕ→ℤ×ℤ
  | [] => (0,0)
  | d::ds =>
    let v := signedGapMax w ds
    let take := w d+v.1
    (max take v.2,take)

theorem signed_gap_bound (w : ℕ→ℤ) (S : ℕ→Bool)
    (prev : Bool) (L : List ℕ) (h : gapTailOK S prev L) :
    ((L.filter S).map w).sum ≤
       if prev then (signedGapMax w L).1 else (signedGapMax w L).2 := by
  induction L generalizing prev with
  | nil => simp [signedGapMax]
  | cons d ds ih =>
    change (prev=true ∨ S d=true) ∧ gapTailOK S (S d) ds at h
    cases hd : S d with
    | true =>
      have ht := ih true (by simpa [hd] using h.2)
      simp only [List.filter_cons,hd,ite_true,List.map_cons,List.sum_cons,signedGapMax]
      have ht' : ((ds.filter S).map w).sum≤(signedGapMax w ds).1 := by simpa using ht
      cases prev
      · simp only [Bool.false_eq_true,ite_false]
        exact add_le_add_right ht' _
      · simp only [ite_true]
        exact le_trans (add_le_add_right ht' _) (le_max_left _ _)
    | false =>
      have hp : prev=true := h.1.resolve_right (by simp [hd])
      subst prev
      have ht := ih false (by simpa [hd] using h.2)
      simp only [List.filter_cons,hd,Bool.false_eq_true,ite_false,signedGapMax,ite_true]
      exact le_trans (by simpa using ht) (le_max_right _ _)

theorem carry_linear_sum (C : ℕ) (W : List ℕ) (x y : ℤ) :
    (W.map (fun w=>x*(w/C:ℕ)+y*(w%C:ℕ))).sum =
      x*(carryQ C W:ℤ)+y*(carryR C W:ℤ) := by
  induction W with
  | nil => simp [carryQ,carryR]
  | cons a W ih =>
    simp only [List.map_cons,List.sum_cons,carryQ,carryR,Nat.cast_add] at *
    rw [ih]
    ring

/-- An actual exact sum with the gap rule can be certified
impossible by a separate signed DP bound at each candidate carry.
An arbitrary fixed contribution, e.g. the two endpoints, is
handled by putting its weights in F. -/
theorem carry_gap_round_obstruction
    (C D : ℕ) (F L : List ℕ) (S : ℕ→Bool)
    (hC : 0<C) (hgap : gapTailOK S true L)
    (hrhi : ℕ)
    (hr : carryR C ((F++L.filter S).map (fun d=>D/d))≤hrhi)
    (certificate : ∀ k : ℕ, D%C+C*k≤hrhi →
      ∃ x y : ℤ,
        (F.map (fun d=>x*((D/d)/C:ℕ)+y*((D/d)%C:ℕ))).sum +
        (signedGapMax (fun d=>x*((D/d)/C:ℕ)+y*((D/d)%C:ℕ)) L).1
          < x*((D/C:ℕ):ℤ)-x*(k:ℤ)+y*((D%C+C*k:ℕ):ℤ)) :
    ((F++L.filter S).map (fun d=>D/d)).sum≠D := by
  intro hs
  obtain ⟨k,hk,hkr⟩ := carry_round_target C D _ hC hs
  obtain ⟨x,y,hcert⟩ := certificate k (hkr ▸ hr)
  let w : ℕ→ℤ := fun d=>x*((D/d)/C:ℕ)+y*((D/d)%C:ℕ)
  have h := signed_gap_bound w S true L hgap
  simp only [ite_true] at h
  have hh := carry_linear_sum C ((F++L.filter S).map (fun d=>D/d)) x y
  simp only [List.map_map,Function.comp_def,List.map_append,List.sum_append] at hh
  change (F.map w).sum+((L.filter S).map w).sum = _ at hh
  change (F.map w).sum + (signedGapMax w L).1 < _ at hcert
  have hh1 : (carryQ C ((F++L.filter S).map (fun d=>D/d)):ℤ)+(k:ℤ)=(D/C:ℕ) := by exact_mod_cast hk
  have hh2 : (carryR C ((F++L.filter S).map (fun d=>D/d)):ℤ)=(D%C+C*k:ℕ) := by exact_mod_cast hkr
  rw [←hh2,←hh1] at hcert
  simp only [List.map_append] at hcert
  nlinarith

#print axioms signed_gap_bound
#print axioms carry_gap_round_obstruction
end Erdos287

namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def carryD26 : ℕ := 26771144400

theorem carry_fixture26 (B : List ℕ)
    (ho : B.Pairwise (·<·))
    (hb : ∀ d∈B,10≤d ∧ d≤26)
    (hends : 10∈B ∧ 26∈B)
    (hg : ∀ d,10≤d→d<26→d∈B∨d+1∈B)
    (hs : unitSum B=1) : False := by
  let S : ℕ→Bool := fun d=>decide (d∈B)
  let L := List.range' 11 15
  have hL : gapTailOK S true L := gap_tail_from_edges S 11 15 true (Or.inl rfl)
    (fun n ha hz=>by simpa [S] using hg n (by omega) (by omega))
  have horden : (List.range' 10 17).Pairwise (·<·) := List.pairwise_lt_range'
  have hEq : (List.range' 10 17).filter S=B := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (horden.filter _) ho
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist ho (horden.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by have h:=hb d hd;omega),decide_eq_true hd⟩
  have hsort : ((List.range' 10 17).filter S) =
      [10]++L.filter S++[26] := by
    have hsplit : List.range' 10 17=[10]++List.range' 11 15++[26] := by decide
    rw [hsplit,List.filter_append,List.filter_append]
    simp [S,L,hends.1,hends.2]
  have hpB : ∀ d∈B,0<d∧d∣carryD26 := by
    intro d hd
    exact (show ∀ n∈Finset.Icc 10 26,0<n∧n∣carryD26 by decide +kernel) d
      (Finset.mem_Icc.mpr (hb d hd))
  have hc := sum_div_eq_of_cleared carryD26 B
    (fun d hd=>(hpB d hd).1) (fun d hd=>(hpB d hd).2)
    ((unitSum_one_iff _ (fun d hd=>(hpB d hd).1)).mp hs)
  rw [←hEq,hsort] at hc
  have hsum : (([10,26]++L.filter S).map (fun d=>carryD26/d)).sum=carryD26 := by
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
    omega
  have hR : carryR 7 (([10,26]++L.filter S).map (fun d=>carryD26/d))≤10 := by
    have hle : ((L.filter S).map (fun d=>carryD26/d%7)).sum ≤
        (L.map (fun d=>carryD26/d%7)).sum := by
      have helper : ∀ V : List ℕ,
          ((V.filter S).map (fun d=>carryD26/d%7)).sum ≤
          (V.map (fun d=>carryD26/d%7)).sum := by
        intro V
        induction V with
        | nil => simp
        | cons d V ih =>
          cases hd : S d <;> simp [hd] <;> omega
      exact helper L
    simp only [carryR,List.map_map,Function.comp_def,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hmax : (L.map (fun d=>carryD26/d%7)).sum=10 := by decide +kernel
    rw [hmax] at hle
    norm_num [carryD26] at *
    omega
  apply carry_gap_round_obstruction 7 carryD26 [10,26] L S (by decide) hL 10 hR _ hsum
  intro k hk
  have hkle : k≤1 := by norm_num [carryD26] at hk;omega
  have hk01 : k=0∨k=1 := by omega
  refine ⟨10,-455291570,?_⟩
  rcases hk01 with rfl|rfl <;> decide +kernel
#print axioms carry_fixture26
end Erdos287

namespace Erdos287
def carryD80 : ℕ := 32433859254793982911622772305630400
theorem carry_fixture80 (B : List ℕ)
    (ho : B.Pairwise (·<·))
    (hb : ∀ d∈B,30≤d ∧ d≤80)
    (hends : 30∈B ∧ 80∈B)
    (hg : ∀ d,30≤d→d<80→d∈B∨d+1∈B)
    (hs : unitSum B=1) : False := by
  let S : ℕ→Bool := fun d=>decide (d∈B)
  let L := List.range' 31 49
  have hL : gapTailOK S true L := gap_tail_from_edges S 31 49 true (Or.inl rfl)
    (fun n ha hz=>by simpa [S] using hg n (by omega) (by omega))
  have horden : (List.range' 30 51).Pairwise (·<·) := List.pairwise_lt_range'
  have hEq : (List.range' 30 51).filter S=B := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (horden.filter _) ho
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist ho (horden.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by have h:=hb d hd;omega),decide_eq_true hd⟩
  have hsort : ((List.range' 30 51).filter S) =
      [30]++L.filter S++[80] := by
    have hsplit : List.range' 30 51=[30]++List.range' 31 49++[80] := by decide
    rw [hsplit,List.filter_append,List.filter_append]
    simp [S,L,hends.1,hends.2]
  have hpB : ∀ d∈B,0<d∧d∣carryD80 := by
    intro d hd
    exact (show ∀ n∈Finset.Icc 30 80,0<n∧n∣carryD80 by decide +kernel) d
      (Finset.mem_Icc.mpr (hb d hd))
  have hc := sum_div_eq_of_cleared carryD80 B
    (fun d hd=>(hpB d hd).1) (fun d hd=>(hpB d hd).2)
    ((unitSum_one_iff _ (fun d hd=>(hpB d hd).1)).mp hs)
  rw [←hEq,hsort] at hc
  have hsum : (([30,80]++L.filter S).map (fun d=>carryD80/d)).sum=carryD80 := by
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
    omega
  have hR : carryR 11 (([30,80]++L.filter S).map (fun d=>carryD80/d))≤29 := by
    have hle : ((L.filter S).map (fun d=>carryD80/d%11)).sum ≤
        (L.map (fun d=>carryD80/d%11)).sum := by
      have helper : ∀ V : List ℕ,
          ((V.filter S).map (fun d=>carryD80/d%11)).sum ≤
          (V.map (fun d=>carryD80/d%11)).sum := by
        intro V
        induction V with
        | nil => simp
        | cons d V ih =>
          cases hd : S d <;> simp [hd] <;> omega
      exact helper L
    simp only [carryR,List.map_map,Function.comp_def,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hmax : (L.map (fun d=>carryD80/d%11)).sum=29 := by decide +kernel
    rw [hmax] at hle
    norm_num [carryD80] at *
    omega
  apply carry_gap_round_obstruction 11 carryD80 [30,80] L S (by decide) hL 29 hR _ hsum
  intro k hk
  have hkle : k≤2 := by norm_num [carryD80] at hk;omega
  have hk01 : k=0∨k=1∨k=2 := by omega
  refine ⟨8,-67012105898334675437237132862872,?_⟩
  rcases hk01 with rfl|rfl|rfl <;> decide +kernel
#print axioms carry_fixture80
end Erdos287

namespace Erdos287
/-- Separate reciprocal range and congruence checks indeed pass
for both regression examples. These witnesses need not coincide. -/
theorem carry26_separate_pass :
    unitSum (List.range' 10 17)>1 ∧ unitSum [10,12,14,16,18,20,22,24,26]<1 ∧
    (([10,11,12,13,15,16,17,18,19,20,22,23,24,25,26].map
      (fun d=>carryD26/d)).sum)%7=carryD26%7 := by decide +kernel

theorem carry80_separate_pass :
    unitSum (List.range' 30 51)>1 ∧
    unitSum ((List.range 26).map (fun i=>30+2*i))<1 ∧
    ((((List.range' 30 51).filter (fun d=>d%11!=0)).map
      (fun d=>carryD80/d)).sum)%11=carryD80%11 := by decide +kernel

#print axioms carry26_separate_pass
#print axioms carry80_separate_pass
end Erdos287
