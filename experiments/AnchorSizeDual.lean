module
public import AnchorSizeEnvelope
public import AnchorRunnerFixed
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

def massAdjust (l : ℚ) (xs : List Nat) : ℚ :=
  unitSum xs-l*xs.length

def segmentDual (upper : Bool) (l C : ℚ) (a b : Nat) (F : List Nat) : Prop :=
  (b=a+2 ∧ a+1∈F ∧ (if upper then 1/(b:ℚ)-l≤C else C≤1/(b:ℚ)-l)) ∨
  ∀ k : Fin (b-a+1), b-a≤2*k.val → 1≤k.val →
    if upper then sizeMaxMass a b (k.val+1)-1/(a:ℚ)-l*k.val≤C
    else C≤sizeMinMass a b (k.val+1)-1/(a:ℚ)-l*k.val

theorem segment_dual_sound (upper : Bool) (l C : ℚ) (a b : Nat) (ys F : List Nat)
    (ha : 0<a) (hab : a<b) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (havoid : ∀ x∈F,x∉a::ys)
    (hcert : segmentDual upper l C a b F) :
    if upper then massAdjust l ys ≤ C else C ≤ massAdjust l ys := by
  have hlen : ys.length+1=(a::ys).length := by simp
  have h1 := gap_index_distance (a::ys) hg 0 ys.length (by omega) (by simp)
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have h := List.getElem_length_sub_one_eq_getLast (l := a::ys) (by simp)
    simpa using h.trans hm
  simp only [List.getElem_cons_zero] at h1
  rw [hlast] at h1
  have hk : 1≤ys.length := by omega
  rcases hcert with ⟨he,hF,hC⟩|hC
  · have hlen' : ys.length=1 := by
      by_contra hn
      have h2 : 1<ys.length := by omega
      have h3 := gap_index_distance (a::ys) hg 0 1 (by omega) (by simp;omega)
      have h4 := gap_index_distance (a::ys) hg 1 ys.length (by omega) (by simp)
      rw [hlast] at h4
      simp only [List.getElem_cons_zero] at h3
      have hx : (a::ys)[1]'(by simp;omega)=a+1 := by omega
      exact havoid _ hF (hx ▸ List.getElem_mem (by simp;omega))
    have hy : ys=[b] := by
      cases ys with
      | nil => simp at hlen'
      | cons d ds =>
        have : ds=[] := List.length_eq_zero_iff.mp (by simpa using hlen')
        subst ds
        simpa using hm
    subst ys
    simpa [massAdjust,unitSum] using hC
  · have hf : ys.length<b-a+1 := by omega
    have hh := hC ⟨ys.length,hf⟩ (show b-a≤2*ys.length by omega) hk
    obtain ⟨hlo,hhi⟩ := anchor_size_mass_envelope a b ys ha hp hg hm
    rw [←hlen] at hlo hhi
    rw [unitSum_cons_explicit] at hlo hhi
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq, massAdjust] at hh ⊢ <;> linarith

def chainDual (upper : Bool) (l : ℚ) (F : List Nat) : List Nat → List ℚ → Prop
  | [_], [] => True
  | a::b::as, C::Cs => segmentDual upper l C a b F ∧ chainDual upper l F (b::as) Cs
  | _,_ => False

theorem anchor_chain_dual (upper : Bool) (l : ℚ) (F : List Nat) (a b : Nat)
    (as ys : List Nat) (Cs : List ℚ)
    (ha : 0<a) (hs : (a::as).Pairwise (· < ·))
    (hmem : ∀ d∈a::as,d∈a::ys) (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hb : (a::as).getLast (by simp)=b) (hm : (a::ys).getLast (by simp)=b)
    (hcert : chainDual upper l F (a::as) Cs) (havoid : ∀ x∈F,x∉a::ys) :
    if upper then massAdjust l ys≤Cs.sum else Cs.sum≤massAdjust l ys := by
  induction as generalizing a ys Cs with
  | nil =>
    have hab : a=b := by simpa using hb
    have hz : ys=[] := by
      cases ys with
      | nil => rfl
      | cons d ds =>
        have hlast : (d::ds).getLast (by simp)=a := by simpa [hab] using hm
        have hmem' : a∈d::ds := hlast ▸ List.getLast_mem (by simp)
        exact (lt_irrefl _ ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hmem')).elim
    subst ys
    cases Cs with
    | nil => cases upper <;> simp [massAdjust,unitSum]
    | cons C Cs => simp [chainDual] at hcert
  | cons d ds ih =>
    cases Cs with
    | nil => simp [chainDual] at hcert
    | cons C Cs =>
      obtain ⟨hC,hCs⟩ := hcert
      have had : a<d := (List.pairwise_cons.mp hs).1 _ (by simp)
      have hdmem := hmem d (by simp)
      have hdys : d∈ys := by
        rcases List.mem_cons.mp hdmem with h|h
        · omega
        · exact h
      obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hdys
      have hw : a::(pre++d::post)=(a::pre++[d])++post := by simp [List.append_assoc]
      have hpre := smallGaps_prefix (a::pre++[d]) post (hw ▸ hg)
      have hpost := smallGaps_suffix (a::pre) (d::post) (by simpa using hg)
      have hpb : ∀ x∈a::(pre++[d]),0<x := by
        intro x hx; apply hp x
        simp only [List.mem_cons,List.mem_append,List.mem_singleton] at *
        tauto
      have hv : ∀ x∈F,x∉a::(pre++[d]) := by
        intro x hx hxm
        exact havoid x hx (by simp only [List.mem_cons,List.mem_append,List.mem_singleton] at *; tauto)
      have h1 := segment_dual_sound upper l C a d (pre++[d]) F ha had hpb (by simpa using hpre) (by simp) hv hC
      have h2 := ih d post Cs (ha.trans had) (List.pairwise_cons.mp hs).2 (by
        intro x hx
        have hx' := hmem x (by simp [hx])
        have hdx : d≤x := by
          rcases List.mem_cons.mp hx with rfl|hx
          · exact le_rfl
          · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ hx).le
        have hord := smallGaps_ordered _ hg
        have hnotpre : x∉a::pre := by
          intro hpre'
          have hpair := List.pairwise_append.mp (show ((a::pre)++d::post).Pairwise (· < ·) by simpa using hord)
          have hlt := hpair.2.2 x hpre' d (by simp)
          omega
        exact (List.mem_append.mp (show x∈(a::pre)++d::post by simpa using hx')).resolve_left hnotpre)
        (by intro x hx; exact hp x (by simp [hx])) hpost (by simpa using hb)
        (by simpa [List.getLast_append] using hm) hCs (by
          intro x hx hxmem
          exact havoid x hx (by simp only [List.mem_cons,List.mem_append] at *; tauto))
      have he : massAdjust l (pre++d::post)=massAdjust l (pre++[d])+massAdjust l post := by
        unfold massAdjust
        rw [show pre++d::post=(pre++[d])++post by simp [List.append_assoc],unitSum_append,List.length_append,Nat.cast_add]
        ring
      rw [he]
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq,List.sum_cons] at * <;> linarith

#print axioms anchor_chain_dual
end Erdos287
