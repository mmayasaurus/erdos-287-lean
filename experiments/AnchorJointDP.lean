module
public import CutStateModulus
@[expose] public section
namespace Erdos287

def gapTailOK (S : Nat→Bool) : Bool → List Nat → Prop
  | _,[] => True
  | prev,d::ds => (prev=true ∨ S d=true) ∧ gapTailOK S (S d) ds

/-- Two boundary states and one residue encode a path of chosen
denominators with no consecutive omissions. -/
def anchoredGapPair (m D : Nat) : List Nat → List Nat × List Nat
  | [] => ([0],[0])
  | d::ds =>
    let prev := anchoredGapPair m D ds
    let take := prev.1.map (fun r => (D/d+r)%m)
    (unionNat take prev.2,take)
def anchoredGapReach (m D : Nat) (prev : Bool) (L : List Nat) : List Nat :=
  if prev then (anchoredGapPair m D L).1 else (anchoredGapPair m D L).2

theorem anchoredGapReach_cons (m D : Nat) (prev : Bool) (d : Nat) (ds : List Nat) :
    anchoredGapReach m D prev (d::ds) =
    let take := (anchoredGapReach m D true ds).map (fun r=>(D/d+r)%m)
    if prev then unionNat take (anchoredGapReach m D false ds) else take := by
  cases prev <;> rfl

theorem anchored_gap_reach_complete (m D : Nat) (S : Nat→Bool)
    (prev : Bool) (L : List Nat) (h : gapTailOK S prev L) :
    ((L.filter S).map (fun d=>D/d)).sum%m∈anchoredGapReach m D prev L := by
  induction L generalizing prev with
  | nil => simp [anchoredGapReach,anchoredGapPair]
  | cons d ds ih =>
    change (prev=true ∨ S d=true) ∧ gapTailOK S (S d) ds at h
    cases hs : S d with
    | false =>
      have hp : prev=true := h.1.resolve_right (by simp [hs])
      have hr := ih false (by simpa [hs] using h.2)
      simp only [List.filter_cons,hs,Bool.false_eq_true,ite_false,anchoredGapReach_cons,hp,ite_true]
      exact (mem_unionNat.mpr (Or.inr hr))
    | true =>
      have hr := ih true (by simpa [hs] using h.2)
      have ht : (D/d+((ds.filter S).map (fun d=>D/d)).sum)%m ∈
        (anchoredGapReach m D true ds).map (fun r=>(D/d+r)%m) := by
        exact List.mem_map.mpr ⟨_,hr,by rw [Nat.add_mod_mod]⟩
      simp only [List.filter_cons,hs,ite_true,List.map_cons,List.sum_cons,anchoredGapReach_cons]
      cases prev
      · exact ht
      · exact mem_unionNat.mpr (Or.inl ht)

/-- Translate the ordinary adjacent-pair gap rule into the
two-state path condition. -/
theorem gap_tail_from_edges (S : Nat→Bool) (a k : Nat) (prev : Bool)
    (hfirst : prev=true ∨ S a=true)
    (hedge : ∀ n,a≤n→n+1<a+k→S n=true ∨ S (n+1)=true) :
    gapTailOK S prev (List.range' a k) := by
  induction k generalizing a prev with
  | zero => simp [List.range',gapTailOK]
  | succ k ih =>
    rw [List.range'_succ]
    change (prev=true ∨ S a=true) ∧ gapTailOK S (S a) (List.range' (a+1) k)
    refine ⟨hfirst,?_⟩
    cases k with
    | zero => simp [List.range',gapTailOK]
    | succ k =>
      apply ih (a+1) (S a)
      · exact hedge a (by omega) (by omega)
      · intro n hn he
        exact hedge n (by omega) (by omega)

/-- Simultaneous prime-state zero requirements give divisibility
by the product of the compressed moduli when they are coprime. -/
theorem two_local_states_product (A : List Nat) (D p q e f : Nat)
    (hp : p.Prime) (hq : q.Prime) (he : 0<e) (hf : 0<f)
    (hD : 0<D) (hpos : ∀ d∈A,0<d) (hdiv : ∀ d∈A,d∣D)
    (hc : (p^(D.factorization p+1-e)).Coprime (q^(D.factorization q+1-f)))
    (h1 : ¬p^e∣(unitSum A).den) (h2 : ¬q^f∣(unitSum A).den) :
    ((A.map (fun d=>D/d)).sum)%(p^(D.factorization p+1-e)*q^(D.factorization q+1-f))=0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero ((subset_local_state_zero A D p e hD hp he hpos hdiv).mp h1))
    (Nat.dvd_of_mod_eq_zero ((subset_local_state_zero A D q f hD hq hf hpos hdiv).mp h2))

#print axioms anchored_gap_reach_complete
#print axioms gap_tail_from_edges
#print axioms two_local_states_product
end Erdos287

namespace Erdos287
theorem anchored_joint_obstruction (A B : List Nat) (D a k p q e f : Nat)
    (hp : p.Prime) (hq : q.Prime) (he : 0<e) (hf : 0<f)
    (hD : 0<D)
    (hA : ∀ d∈A,0<d ∧ d∣D)
    (hB : ∀ d∈B,0<d ∧ d∣D)
    (ho : B.Pairwise (· < ·))
    (hbound : ∀ d∈B,a≤d ∧ d<a+k)
    (hg : ∀ n,a≤n→n+1<a+k→n∈B∨n+1∈B)
    (hc : (p^(D.factorization p+1-e)).Coprime (q^(D.factorization q+1-f)))
    (hs : unitSum (A++B)=1)
    (hcheck : ∀ r∈anchoredGapReach
      (p^(D.factorization p+1-e)*q^(D.factorization q+1-f)) D true (List.range' a k),
      (((A.map (fun d=>D/d)).sum)+r)%(p^(D.factorization p+1-e)*q^(D.factorization q+1-f))≠0) : False := by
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
  have hr := anchored_gap_reach_complete
    (p^(D.factorization p+1-e)*q^(D.factorization q+1-f)) D S true L ht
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
  have h1 : ¬p^e∣(unitSum (A++B)).den := by
    rw [hs]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (one_lt_pow₀ hp.one_lt (by omega : e≠0))
  have h2 : ¬q^f∣(unitSum (A++B)).den := by
    rw [hs]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (one_lt_pow₀ hq.one_lt (by omega : f≠0))
  have hm := two_local_states_product (A++B) D p q e f hp hq he hf hD hpos hdiv hc h1 h2
  simp only [List.map_append,List.sum_append] at hm
  exact hcheck _ hr (by rwa [Nat.add_mod_mod])

#print axioms anchored_joint_obstruction
end Erdos287

namespace Erdos287
def jointD35 : Nat := 144403552893600
theorem anchored_joint_fixture35 (B : List Nat) (ho : B.Pairwise (· < ·))
    (hB : ∀ d∈B,8≤d ∧ d≤35)
    (hg : ∀ n,8≤n→n<35→n∈B∨n+1∈B)
    (hs : unitSum ([5,6,7]++B)=1) : False := by
  apply anchored_joint_obstruction [5,6,7] B jointD35 8 28 7 17 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun d hd=> (show ∀ n∈Finset.Icc 8 35,0<n ∧ n∣jointD35 by decide +kernel) d (Finset.mem_Icc.mpr (hB d hd)))
    ho (fun d hd=>by have :=hB d hd; omega)
    (fun n ha hb=>hg n ha (by omega)) (by decide +kernel) hs
  have h : ∀ r∈(anchoredGapReach (7^(jointD35.factorization 7+1-1)*17^(jointD35.factorization 17+1-1)) jointD35 true (List.range' 8 28)).toFinset,
      ((([5,6,7].map (fun d=>jointD35/d)).sum)+r)%(7^(jointD35.factorization 7+1-1)*17^(jointD35.factorization 17+1-1))≠0 := by decide +kernel
  intro r hr
  exact h r (List.mem_toFinset.mpr hr)

theorem fixture35_single_screen_passes :
    1∈anchoredGapReach 7 jointD35 true (List.range' 8 28) ∧
    0∈anchoredGapReach 17 jointD35 true (List.range' 8 28) := by decide +kernel
#print axioms anchored_joint_fixture35
#print axioms fixture35_single_screen_passes
end Erdos287

namespace Erdos287
/-- Generic product modulus screen for any family of levels
whose compressed moduli have a proven common product. -/
theorem anchored_gap_product_obstruction (A B : List Nat) (D a k m : Nat)
    (hD : 0<D) (hmod : m∣D)
    (hA : ∀ d∈A,0<d ∧ d∣D)
    (hB : ∀ d∈B,0<d ∧ d∣D)
    (ho : B.Pairwise (· < ·))
    (hbound : ∀ d∈B,a≤d ∧ d<a+k)
    (hg : ∀ n,a≤n→n+1<a+k→n∈B∨n+1∈B)
    (hs : unitSum (A++B)=1)
    (hcheck : ∀ r∈anchoredGapReach m D true (List.range' a k),
      (((A.map (fun d=>D/d)).sum)+r)%m≠0) : False := by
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
  have hr := anchored_gap_reach_complete m D S true L ht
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
  exact hcheck _ hr (by rw [Nat.add_mod_mod,hsum,Nat.mod_eq_zero_of_dvd hmod])

def jointD31 : Nat := 72201776446800
theorem anchored_triple_fixture31 (B : List Nat) (ho : B.Pairwise (· < ·))
    (hB : ∀ d∈B,7≤d ∧ d≤31)
    (hg : ∀ n,7≤n→n<31→n∈B∨n+1∈B)
    (hs : unitSum ([5,6]++B)=1) : False := by
  apply anchored_gap_product_obstruction [5,6] B jointD31 7 25 1001 (by decide) (by decide)
    (by decide)
    (fun d hd=> (show ∀ n∈Finset.Icc 7 31,0<n ∧ n∣jointD31 by decide +kernel) d (Finset.mem_Icc.mpr (hB d hd)))
    ho (fun d hd=>by have :=hB d hd; omega)
    (fun n ha hb=>hg n ha (by omega)) hs
  have h : ∀ r∈(anchoredGapReach 1001 jointD31 true (List.range' 7 25)).toFinset,
      ((([5,6].map (fun d=>jointD31/d)).sum)+r)%1001≠0 := by decide +kernel
  intro r hr
  exact h r (List.mem_toFinset.mpr hr)
theorem fixture31_pair_screens_pass :
    0∈anchoredGapReach 77 jointD31 true (List.range' 7 25) ∧
    0∈anchoredGapReach 91 jointD31 true (List.range' 7 25) ∧
    0∈anchoredGapReach 143 jointD31 true (List.range' 7 25) := by decide +kernel

#print axioms anchored_gap_product_obstruction
#print axioms anchored_triple_fixture31
#print axioms fixture31_pair_screens_pass
end Erdos287
