module
public import RequestBitset
public import CofactorCoverage
public import AnchorSizeEnvelope

@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def size_gapTailOK (S : Nat→Bool) : Bool → List Nat → Prop
  | _,[] => True
  | prev,d::ds => (prev=true ∨ S d=true) ∧ size_gapTailOK S (S d) ds


theorem size_gap_tail_from_edges (S : Nat→Bool) (a k : Nat) (prev : Bool)
    (hfirst : prev=true ∨ S a=true)
    (hedge : ∀ n,a≤n→n+1<a+k→S n=true ∨ S (n+1)=true) :
    size_gapTailOK S prev (List.range' a k) := by
  induction k generalizing a prev with
  | zero => simp [List.range',size_gapTailOK]
  | succ k ih =>
    rw [List.range'_succ]
    change (prev=true ∨ S a=true) ∧ size_gapTailOK S (S a) (List.range' (a+1) k)
    refine ⟨hfirst,?_⟩
    cases k with
    | zero => simp [List.range',size_gapTailOK]
    | succ k =>
      apply ih (a+1) (S a)
      · exact hedge a (by omega) (by omega)
      · intro n hn he
        exact hedge n (by omega) (by omega)


def size_lastSelection (S : Nat→Bool) (prev : Bool) : List Nat → Bool
  | [] => prev
  | d::ds => size_lastSelection S (S d) ds


theorem size_interior_pair_present (xs : List Nat) (d : Nat)
    (hg : smallGaps xs) (hl : ∃ x∈xs,x≤d) (hr : ∃ x∈xs,d+1≤x) :
    d∈xs ∨ d+1∈xs := by
  by_contra h
  push Not at h
  obtain ⟨a,ha,ha'⟩ := hl
  obtain ⟨b,hb,hb'⟩ := hr
  apply no_internal_two_omissions xs d hg _ _ h.1 h.2
  · exact ⟨a,ha,lt_of_le_of_ne ha' (fun e=>h.1 (e ▸ ha))⟩
  · exact ⟨b,hb,lt_of_le_of_ne hb' (fun e=>h.2 (e.symm ▸ hb))⟩

def weightedBlockBits (m : Nat) (W : Nat→Nat) (out : Bool) : List Nat → Nat × Nat
  | [] => (if out then 1 else 0,if out then 0 else 1)
  | d::ds =>
    let pre := weightedBlockBits m W out ds
    let take := rotateResidues m (W d) pre.1
    (take ||| pre.2,take)
def weightedBoundaryBits (m : Nat) (W : Nat→Nat) (input output : Bool) (L : List Nat) : Nat :=
  if input then (weightedBlockBits m W output L).1 else (weightedBlockBits m W output L).2

theorem weightedBoundaryBits_cons (m : Nat) (W : Nat→Nat) (input output : Bool) (d : Nat) (ds : List Nat) :
    weightedBoundaryBits m W input output (d::ds) =
    let take := rotateResidues m (W d) (weightedBoundaryBits m W true output ds)
    if input then take ||| weightedBoundaryBits m W false output ds else take := by
  cases input <;> rfl
theorem weightedBoundaryBits_complete (m : Nat) (W : Nat→Nat) (hm : 0<m) (S : Nat→Bool)
    (input : Bool) (L : List Nat) (h : size_gapTailOK S input L) :
    (weightedBoundaryBits m W input (size_lastSelection S input L) L).testBit
      (((L.filter S).map W).sum%m)=true := by
  induction L generalizing input with
  | nil => cases input <;> simp [weightedBoundaryBits,weightedBlockBits,size_lastSelection,Nat.testBit_zero]
  | cons d ds ih =>
    change (input=true ∨ S d=true) ∧ size_gapTailOK S (S d) ds at h
    cases hd : S d with
    | false =>
      have hp : input=true := h.1.resolve_right (by simp [hd])
      have hb := ih false (by simpa [hd] using h.2)
      simp only [List.filter_cons,hd,Bool.false_eq_true,ite_false,weightedBoundaryBits_cons,hp,ite_true,size_lastSelection,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr hb
    | true =>
      have hb := ih true (by simpa [hd] using h.2)
      have hh := rotateResidues_complete m (W d) _ _ hm (Nat.mod_lt _ hm) hb
      rw [Nat.add_mod_mod] at hh
      simp only [List.filter_cons,hd,ite_true,List.map_cons,List.sum_cons,weightedBoundaryBits_cons,size_lastSelection]
      cases input
      · exact hh
      · simp only [ite_true,Nat.testBit_or,Bool.or_eq_true]; exact Or.inl hh

theorem sum_weight_mod (xs : List Nat) (W V : Nat→Nat) (m : Nat)
    (h : ∀ d∈xs,W d%m=V d%m) :
    (xs.map W).sum%m=(xs.map V).sum%m := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_mod (W d),Nat.add_mod (V d),h d (by simp),ih (fun d hd=>h d (by simp [hd]))]

theorem size_last_selection_last (S : Nat→Bool) (input : Bool) (L : List Nat) (hne : L≠[]) :
    size_lastSelection S input L = S (L.getLast hne) := by
  induction L generalizing input with
  | nil => contradiction
  | cons d ds ih =>
    cases ds with
    | nil => rfl
    | cons e es => exact ih (S d) (by simp)

/-- Lift the reciprocal congruence into a modulus encoding also the exact
cardinality (provided q exceeds the length). Both endpoints are selected. -/
theorem gap_size_residue_exclusion (a b m q D : Nat) (W : Nat→Nat) (ys : List Nat)
    (ha : 0<a) (hab : a≤b) (hm : 0<m) (hq : 0<q) (_hc : m.Coprime q)
    (h : Counterexample (a::ys)) (hl : (a::ys).getLast (by simp)=b)
    (hD : m∣D) (hdiv : ∀ d∈List.range' a (b-a+1),d∣D)
    (hw : ∀ d∈List.range' a (b-a+1),W d%m=(D/d)%m ∧ W d%q=1%q)
    (hcheck : ∀ n : Fin (b-a+2),sizeMinMass a b n.val≤1 → 1≤sizeMaxMass a b n.val →
       ∀ t : Fin (m*q), t.val%m=0 → t.val%q=n.val%q →
       (weightedBoundaryBits (m*q) W false true (List.range' a (b-a+1))).testBit t.val=false) : False := by
  let xs := a::ys
  let S : Nat→Bool := fun d=>decide (d∈xs)
  let L := List.range' a (b-a+1)
  have hg : smallGaps xs := h.2.2.1
  have hp : ∀ d∈xs,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have hb : b∈xs := hl ▸ List.getLast_mem (by simp [xs])
  have hmem : ∀ d∈xs,d∈L := by
    intro d hd
    have ho := smallGaps_ordered xs hg
    have hlo : a≤d := by
      rcases List.mem_cons.mp hd with rfl|hd
      · rfl
      · exact ((List.pairwise_cons.mp ho).1 d hd).le
    have hhi : d≤b := by
      have hlast := List.getLast_mem (l:=xs) (by simp [xs])
      have hmax := List.pairwise_iff_getElem.mp ho
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
      have hlast' : xs[xs.length-1]'(by simp [xs])=b := (List.getElem_length_sub_one_eq_getLast (by simp [xs])).trans hl
      by_cases hi' : i=xs.length-1
      · subst i; omega
      · have hh := hmax i (xs.length-1) hi (by simp [xs]) (by omega)
        omega
    exact List.mem_range'_1.mpr (by omega)
  have hLs := List.pairwise_lt_range' (s := a) (n := b-a+1)
  have hEq : L.filter S=xs := by
    apply List.Sublist.antisymm
    · apply sorted_subset_sublist (hLs.filter _) (smallGaps_ordered xs hg)
      intro d hd
      exact of_decide_eq_true (List.mem_filter.mp hd).2
    · apply sorted_subset_sublist (smallGaps_ordered xs hg) (hLs.filter _)
      intro d hd
      exact List.mem_filter.mpr ⟨hmem d hd,decide_eq_true hd⟩
  have htail : size_gapTailOK S false L := size_gap_tail_from_edges S a (b-a+1) false
    (Or.inr (by simp [S,xs])) (by
      intro n hn hn'
      have hpair := size_interior_pair_present xs n hg ⟨a,by simp [xs],hn⟩ ⟨b,hb,by omega⟩
      simpa [S] using hpair)
  have hlast : L.getLast (by simp [L])=b := by
    rw [← List.getElem_length_sub_one_eq_getLast (by simp [L])]
    simp [L]
    omega
  have ht : size_lastSelection S false L=true := by
    rw [size_last_selection_last S false L (by simp [L]),hlast]
    simp [S,hb]
  have hr := weightedBoundaryBits_complete (m*q) W (Nat.mul_pos hm hq) S false L htail
  rw [ht,hEq] at hr
  have hsum := sum_div_eq_of_cleared D xs hp (fun d hd=>hdiv _ (hmem _ hd)) h.2.2.2
  have hres := sum_weight_mod xs W (fun d=>D/d) m (fun d hd=>(hw d (hmem d hd)).1)
  rw [hsum,Nat.mod_eq_zero_of_dvd hD] at hres
  have hcount := sum_weight_mod xs W (fun _=>1) q (fun d hd=>(hw d (hmem d hd)).2)
  simp at hcount
  have hlen : xs.length<b-a+2 := by
    have hsub := List.subperm_of_subset (smallGaps_nodup xs hg) hmem
    have hle := hsub.length_le
    simpa [L] using (show xs.length<b-a+2 by simp [L] at hle;omega)
  have hmass := anchor_size_mass_envelope a b ys ha hp hg hl
  have he := (unitSum_one_iff xs hp).mpr h.2.2.2
  change unitSum (a::ys)=1 at he
  rw [he] at hmass
  let t : Fin (m*q) := ⟨(xs.map W).sum%(m*q),Nat.mod_lt _ (Nat.mul_pos hm hq)⟩
  have hmod1 : t.val%m=0 := by dsimp [t]; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m q),hres]
  have hmod2 : t.val%q=xs.length%q := by dsimp [t]; rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q m),hcount]
  have hf := hcheck ⟨xs.length,hlen⟩ hmass.1 hmass.2 t hmod1 hmod2
  exact Bool.noConfusion (hf.symm.trans hr)
#print axioms gap_size_residue_exclusion
end Erdos287
