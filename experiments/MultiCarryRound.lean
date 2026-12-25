module
public import CarryRound
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A joint signed score using any number of remainder coordinates.
The first coordinate is exact cleared mass. -/
def multiCarryWeight (a : ℤ) (K : List (ℕ×ℤ)) (w : ℕ) : ℤ :=
  a*(w:ℤ)+(K.map (fun z=>z.2*((w%z.1:ℕ):ℤ))).sum

theorem multiCarryR_cons (K : List (ℕ×ℤ)) (w : ℕ) (W : List ℕ) :
    (K.map (fun z=>z.2*(carryR z.1 (w::W):ℤ))).sum =
      (K.map (fun z=>z.2*((w%z.1:ℕ):ℤ))).sum+
      (K.map (fun z=>z.2*(carryR z.1 W:ℤ))).sum := by
  induction K with
  | nil => simp
  | cons z K ih =>
    simp only [List.map_cons,List.sum_cons,carryR,Nat.cast_add,mul_add] at *
    rw [ih]
    ring

theorem multiCarryWeight_sum (a : ℤ) (K : List (ℕ×ℤ)) (W : List ℕ) :
    (W.map (multiCarryWeight a K)).sum =
      a*(W.sum:ℤ)+(K.map (fun z=>z.2*(carryR z.1 W:ℤ))).sum := by
  induction W with
  | nil =>
    simp only [List.map_nil,List.sum_nil,carryR,Nat.cast_zero,mul_zero,zero_add]
    induction K with
    | nil => simp
    | cons z K ih => simpa only [List.map_cons,List.sum_cons,Int.mul_zero,zero_add] using ih
  | cons w W ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    rw [ih,multiCarryR_cons]
    unfold multiCarryWeight
    ring

/-- Each coordinate of the residual vector is an exact integer
carry. Testing a combined linear score for all allowed carries
does not require a Cartesian-product residue DP. -/
theorem multiCarry_gap_obstruction
    (D C E : ℕ) (F L : List ℕ) (S : ℕ→Bool)
    (hC : 0<C) (hE : 0<E) (hgap : gapTailOK S true L)
    (rhi shi : ℕ)
    (hr : carryR C ((F++L.filter S).map (fun d=>D/d))≤rhi)
    (ht : carryR E ((F++L.filter S).map (fun d=>D/d))≤shi)
    (cert : ∀ k l : ℕ, D%C+C*k≤rhi → D%E+E*l≤shi →
       ∃ a x y : ℤ,
       (F.map (fun d=>multiCarryWeight a [(C,x),(E,y)] (D/d))).sum +
       (signedGapMax (fun d=>multiCarryWeight a [(C,x),(E,y)] (D/d)) L).1
       < a*(D:ℤ)+x*(D%C+C*k:ℕ)+y*(D%E+E*l:ℕ)) :
    ((F++L.filter S).map (fun d=>D/d)).sum≠D := by
  intro hs
  let W := (F++L.filter S).map (fun d=>D/d)
  obtain ⟨k,_,hk⟩ := carry_round_target C D W hC hs
  obtain ⟨l,_,hl⟩ := carry_round_target E D W hE hs
  obtain ⟨a,x,y,hcert⟩ := cert k l (hk ▸ hr) (hl ▸ ht)
  let w := fun d : ℕ=>multiCarryWeight a [(C,x),(E,y)] (D/d)
  have h := signed_gap_bound w S true L hgap
  simp only [ite_true] at h
  have hh := multiCarryWeight_sum a [(C,x),(E,y)] W
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hh
  have hs' : W.sum=D := hs
  rw [hs',hk,hl] at hh
  have hh' : (F.map w).sum+((L.filter S).map w).sum =
      a*(D:ℤ)+x*(D%C+C*k:ℕ)+y*(D%E+E*l:ℕ) := by
    dsimp [W] at hh
    simp only [List.map_map,Function.comp_def,List.map_append,List.sum_append] at hh
    change (F.map w).sum+((L.filter S).map w).sum = _ at hh
    push_cast at hh ⊢
    linarith
  change (F.map w).sum+(signedGapMax w L).1 < _ at hcert
  linarith

#print axioms multiCarryWeight_sum
#print axioms multiCarry_gap_obstruction
end Erdos287

namespace Erdos287
def multiD27 : ℕ := 80313433200
theorem multi_carry_fixture27 (B : List ℕ)
    (ho : B.Pairwise (·<·))
    (hb : ∀ d∈B,10≤d ∧ d≤27)
    (hends : 10∈B ∧ 27∈B)
    (hg : ∀ d,10≤d→d<27→d∈B∨d+1∈B)
    (hs : unitSum B=1) : False := by
  let S : ℕ→Bool := fun d=>decide (d∈B)
  let L := List.range' 11 16
  have hL : gapTailOK S true L := gap_tail_from_edges S 11 16 true (Or.inl rfl)
    (fun n ha hz=>by simpa [S] using hg n (by omega) (by omega))
  have horden : (List.range' 10 18).Pairwise (·<·) := List.pairwise_lt_range'
  have hEq : (List.range' 10 18).filter S=B := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (horden.filter _) ho
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist ho (horden.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by have h:=hb d hd;omega),decide_eq_true hd⟩
  have hsort : ((List.range' 10 18).filter S) =
      [10]++L.filter S++[27] := by
    have hsplit : List.range' 10 18=[10]++List.range' 11 16++[27] := by decide
    rw [hsplit,List.filter_append,List.filter_append]
    simp [S,L,hends.1,hends.2]
  have hpB : ∀ d∈B,0<d∧d∣multiD27 := by
    intro d hd
    exact (show ∀ n∈Finset.Icc 10 27,0<n∧n∣multiD27 by decide +kernel) d
      (Finset.mem_Icc.mpr (hb d hd))
  have hc := sum_div_eq_of_cleared multiD27 B
    (fun d hd=>(hpB d hd).1) (fun d hd=>(hpB d hd).2)
    ((unitSum_one_iff _ (fun d hd=>(hpB d hd).1)).mp hs)
  rw [←hEq,hsort] at hc
  have hsum : (([10,27]++L.filter S).map (fun d=>multiD27/d)).sum=multiD27 := by
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
    omega
  have hR : carryR 5 (([10,27]++L.filter S).map (fun d=>multiD27/d))≤3 := by
    have hle : ((L.filter S).map (fun d=>multiD27/d%5)).sum ≤
        (L.map (fun d=>multiD27/d%5)).sum := by
      have helper : ∀ V : List ℕ,
          ((V.filter S).map (fun d=>multiD27/d%5)).sum ≤
          (V.map (fun d=>multiD27/d%5)).sum := by
        intro V
        induction V with
        | nil => simp
        | cons d V ih =>
          cases hd : S d <;> simp [hd] <;> omega
      exact helper L
    simp only [carryR,List.map_map,Function.comp_def,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hmax : (L.map (fun d=>multiD27/d%5)).sum=3 := by decide +kernel
    rw [hmax] at hle
    norm_num [multiD27] at *
    omega
  have hT : carryR 11 (([10,27]++L.filter S).map (fun d=>multiD27/d))≤19 := by
    have hle : ((L.filter S).map (fun d=>multiD27/d%11)).sum ≤
        (L.map (fun d=>multiD27/d%11)).sum := by
      have helper : ∀ V : List ℕ,
          ((V.filter S).map (fun d=>multiD27/d%11)).sum ≤
          (V.map (fun d=>multiD27/d%11)).sum := by
        intro V
        induction V with
        | nil => simp
        | cons d V ih =>
          cases hd : S d <;> simp [hd] <;> omega
      exact helper L
    simp only [carryR,List.map_map,Function.comp_def,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have hmax : (L.map (fun d=>multiD27/d%11)).sum=19 := by decide +kernel
    rw [hmax] at hle
    norm_num [multiD27] at *
    omega
  apply multiCarry_gap_obstruction multiD27 5 11 [10,27] L S (by decide) (by decide) hL 3 19 hR hT _ hsum
  intro k l hk hl
  have hk0 : k=0 := by norm_num [multiD27] at hk;omega
  have hl01 : l=0∨l=1 := by norm_num [multiD27] at hl;omega
  subst k
  rcases hl01 with rfl|rfl
  · exact ⟨3,-123559128,-1894206515,by decide +kernel⟩
  · exact ⟨1,-1070845776,-811246800,by decide +kernel⟩
#print axioms multi_carry_fixture27
end Erdos287

namespace Erdos287
def multiW27 (S : List ℕ) : ℕ := (S.map (fun d=>multiD27/d)).sum
def multiR27 (C : ℕ) (S : List ℕ) : ℕ :=
  carryR C (S.map (fun d=>multiD27/d))
def mod5lo27 : List ℕ := [10,12,13,14,15,16,18,20,22,24,26,27]
def mod5hi27 : List ℕ := [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27]
def mod11a27 : List ℕ := [10,11,12,13,15,16,17,18,19,20,21,23,24,25,26,27]
def mod11b27 : List ℕ := [10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,26,27]
def mod11c27 : List ℕ := [10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27]
def jointMod27 : List ℕ := [10,12,13,14,15,16,17,18,19,20,21,23,24,26,27]
def multiValid27 (S : List ℕ) : Prop :=
  S.Pairwise (·<·) ∧ S.head?=some 10 ∧ S.getLast?=some 27 ∧
  ∀ i : Fin (S.length-1), S[i.val+1]!≤S[i.val]!+2

theorem multi27_witness_valid :
    multiValid27 mod5lo27 ∧ multiValid27 mod5hi27 ∧
    multiValid27 mod11a27 ∧ multiValid27 mod11b27 ∧
    multiValid27 mod11c27 ∧ multiValid27 jointMod27 := by unfold multiValid27; decide +kernel

/-- Separate 2-coordinate convex tests cannot exclude the target:
these are exact convex combinations of gap-valid point vectors. -/
theorem multi27_convex5 :
    (361225717*(multiW27 mod5lo27:ℤ)+4352554523*(multiW27 mod5hi27:ℤ))=4713780240*(multiD27:ℤ) ∧
    (361225717*(multiR27 5 mod5lo27:ℤ)+4352554523*(multiR27 5 mod5hi27:ℤ))=0 := by decide +kernel

theorem multi27_convex11 :
    (121207963*(multiW27 mod11a27:ℤ)+296004677*(multiW27 mod11b27:ℤ)+104303160*(multiW27 mod11c27:ℤ))=521515800*(multiD27:ℤ) ∧
    (121207963*(multiR27 11 mod11a27:ℤ)+296004677*(multiR27 11 mod11b27:ℤ)+104303160*(multiR27 11 mod11c27:ℤ))=521515800*11 := by decide +kernel

/-- Pure joint modular reachability also passes. -/
theorem multi27_joint_mod_pass :
    multiR27 5 jointMod27%5=0 ∧ multiR27 11 jointMod27%11=0 := by decide +kernel

#print axioms multi27_witness_valid
#print axioms multi27_convex5
#print axioms multi27_convex11
#print axioms multi27_joint_mod_pass
end Erdos287

namespace Erdos287
/-- Arbitrarily many positive moduli are permitted. A certificate
chooses a signed mass coefficient and a signed list of remainder
coefficients for each jointly feasible carry vector. -/
theorem multiCarry_gap_general (D : ℕ) (F L M : List ℕ)
    (S : ℕ→Bool) (hgap : gapTailOK S true L)
    (hM : ∀ C∈M,0<C) (cap : ℕ→ℕ)
    (hcap : ∀ C∈M,carryR C ((F++L.filter S).map (fun d=>D/d))≤cap C)
    (cert : ∀ k : ℕ→ℕ, (∀ C∈M,D%C+C*k C≤cap C) →
      ∃ (a : ℤ) (K : List (ℕ×ℤ)),
        (∀ z∈K,z.1∈M) ∧
        (F.map (fun d=>multiCarryWeight a K (D/d))).sum+
        (signedGapMax (fun d=>multiCarryWeight a K (D/d)) L).1
          < a*(D:ℤ)+(K.map (fun z=>z.2*((D%z.1+z.1*k z.1:ℕ):ℤ))).sum) :
    ((F++L.filter S).map (fun d=>D/d)).sum≠D := by
  classical
  intro hs
  let W := (F++L.filter S).map (fun d=>D/d)
  have hk (C : ℕ) (hc : C∈M) :
      ∃ k : ℕ, carryR C W=D%C+C*k := by
    obtain ⟨k,_,he⟩ := carry_round_target C D W (hM C hc) hs
    exact ⟨k,he⟩
  let k : ℕ→ℕ := fun C=>if hc : C∈M then Classical.choose (hk C hc) else 0
  have hkr (C : ℕ) (hc : C∈M) : carryR C W=D%C+C*k C := by
    simp only [k,dite_eq_left hc]
    exact Classical.choose_spec (hk C hc)
  obtain ⟨a,K,hKM,hcert⟩ := cert k (fun C hc=>by rw [←hkr C hc]; exact hcap C hc)
  let w : ℕ→ℤ := fun d=>multiCarryWeight a K (D/d)
  have hh := multiCarryWeight_sum a K W
  have hEq : K.map (fun z=>z.2*(carryR z.1 W:ℤ)) =
      K.map (fun z=>z.2*((D%z.1+z.1*k z.1:ℕ):ℤ)) := by
    apply List.map_congr_left
    intro z hz
    rw [hkr z.1 (hKM z hz)]
  have hs' : W.sum=D := hs
  rw [hs',hEq] at hh
  dsimp [W] at hh
  simp only [List.map_map,Function.comp_def,List.map_append,List.sum_append] at hh
  change (F.map w).sum+((L.filter S).map w).sum = _ at hh
  have h := signed_gap_bound w S true L hgap
  simp only [ite_true] at h
  change (F.map w).sum+(signedGapMax w L).1 < _ at hcert
  push_cast at hcert
  linarith
#print axioms multiCarry_gap_general
end Erdos287
