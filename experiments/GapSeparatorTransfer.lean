module
public import GapSeparatorFixture
public import Mathlib.Data.Nat.GCD.BigOperators
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- State numerators follow from divisibility by the two cut covers,
without any choice enumeration. -/
theorem cleared_cut_divisible (D w A B : ℕ)
    (hw : w≤D) (hA : A∣w) (hB : B∣D-w) (hBD : B∣D) :
    A.lcm B∣w := by
  have hb : B∣w := by
    have h := Nat.dvd_sub hBD hB
    rwa [Nat.sub_sub_self hw] at h
  exact Nat.lcm_dvd hA hb

/-- For a global denominator D, if each selected cleared weight in a
prefix and suffix is divisible by the respective divisors, the
prefix weight is divisible by their lcm. -/
theorem cleared_cut_finset (D A B : ℕ) (P Q : Finset ℕ) (w : ℕ→ℕ)
    (hP : ∀ i∈P,A∣w i) (hQ : ∀ i∈Q,B∣w i)
    (hD : B∣D) (ht : (∑ i∈P,w i)+(∑ i∈Q,w i)=D) :
    A.lcm B∣∑ i∈P,w i := by
  have hp : A∣∑ i∈P,w i := Finset.dvd_sum hP
  have hq : B∣∑ i∈Q,w i := Finset.dvd_sum hQ
  apply cleared_cut_divisible D _ A B (by omega) hp _ hD
  rwa [show D-(∑ i∈P,w i)=∑ i∈Q,w i by omega]

/-- Exact mass transition on two local grids, certified using global
integer weights only in the proof, not in the checker. -/
theorem cleared_site_transition (D A B d k l v : ℕ) (x : Bool)
    (hD : 0<D) (hA : 0<A) (hB : 0<B) (hd : 0<d)
    (hAd : A∣D) (hBd : B∣D) (hdd : d∣D)
    (hk : k*(D/A)=v)
    (hl : l*(D/B)=v+(if x then D/d else 0)) :
    A*d*l=B*(d*k+if x then A else 0) := by
  have h1 : A*(D/A)=D := Nat.mul_div_cancel' hAd
  have h2 : B*(D/B)=D := Nat.mul_div_cancel' hBd
  have h3 : d*(D/d)=D := Nat.mul_div_cancel' hdd
  have hk' : D*k=A*v := by
    calc
      D*k=(A*(D/A))*k:=by rw [h1]
      _=A*(k*(D/A)):=by ring
      _=_:=by rw [hk]
  have hl' : D*l=B*(v+(if x then D/d else 0)) := by
    calc
      D*l=(B*(D/B))*l:=by rw [h2]
      _=B*(l*(D/B)):=by ring
      _=_:=by rw [hl]
  apply Nat.eq_of_mul_eq_mul_left hD
  calc
    D*(A*d*l)=A*d*(D*l):=by ring
    _=A*d*(B*(v+(if x then D/d else 0))):=by rw [hl']
    _=D*(B*(d*k+if x then A else 0)):=by
      cases x
      · simp only [Bool.false_eq_true,ite_false,add_zero]
        calc
          A*d*(B*v)=B*d*(A*v):=by ring
          _=B*d*(D*k):=by rw [←hk']
          _=D*(B*(d*k)):=by ring
      · simp only [ite_true]
        calc
          A*d*(B*(v+D/d))=B*d*(A*v)+A*B*(d*(D/d)):=by ring
          _=B*d*(D*k)+A*B*D:=by rw [←hk',h3]
          _=D*(B*(d*k+A)):=by ring

#print axioms cleared_cut_divisible
#print axioms cleared_cut_finset
#print axioms cleared_site_transition
end Erdos287

namespace Erdos287
/-- Binary choices on a finite set of remaining sites. For an arbitrary
processed set P, the required mask is precisely the unprocessed sites
adjacent to an omitted processed site. -/
def futureRequired (P Q S : Finset ℕ) : Finset ℕ :=
  Q.filter (fun d=>∃ u∈P,u∉S∧(u+1=d∨d+1=u))

def neighborsIn (d : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  Q.filter (fun e=>d+1=e∨e+1=d)

theorem futureRequired_update (P Q S : Finset ℕ) (d : ℕ)
    (hdQ : d∈Q) (hgap : ∀ u∈P,∀ v∈Q,(u+1=v∨v+1=u)→u∈S∨v∈S) :
    gapMaskStep d (neighborsIn d (Q.erase d)) (futureRequired P Q S)
      (decide (d∈S))=some (futureRequired (insert d P) (Q.erase d) S) := by
  classical
  have hallow : d∉futureRequired P Q S∨d∈S := by
    by_cases hs : d∈S
    · exact Or.inr hs
    · left
      intro hm
      obtain ⟨_,u,hu,hns,had⟩ := Finset.mem_filter.mp hm
      exact hs ((hgap u hu d hdQ had).resolve_left hns)
  by_cases hs : d∈S
  · simp only [hs,decide_true,gapMaskStep_keep]
    congr 1
    ext e
    simp only [Finset.mem_erase,Finset.mem_filter,futureRequired,Finset.mem_insert]
    constructor
    · rintro ⟨hne,hQ,u,hu,hns,had⟩
      exact ⟨⟨hne,hQ⟩,u,Or.inr hu,hns,had⟩
    · rintro ⟨⟨hne,hQ⟩,u,hu,hns,had⟩
      have huP : u∈P := by
        rcases hu with h|h
        · subst u; contradiction
        · exact h
      exact ⟨hne,hQ,u,huP,hns,had⟩
  · have hm : d∉futureRequired P Q S := hallow.resolve_right hs
    simp only [hs,decide_false,gapMaskStep_omit d _ _ hm]
    congr 1
    ext e
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_filter,futureRequired,
      neighborsIn,Finset.mem_insert]
    constructor
    · rintro (⟨hne,hQ,u,hu,hns,had⟩|⟨⟨hne,hQ⟩,had⟩)
      · exact ⟨⟨hne,hQ⟩,u,Or.inr hu,hns,had⟩
      · exact ⟨⟨hne,hQ⟩,d,Or.inl rfl,hs,had⟩
    · rintro ⟨⟨hne,hQ⟩,u,hu,hns,had⟩
      rcases hu with he|hu
      · subst u;exact Or.inr ⟨⟨hne,hQ⟩,had⟩
      · exact Or.inl ⟨hne,hQ,u,hu,hns,had⟩
#print axioms futureRequired_update
end Erdos287

namespace Erdos287
open scoped BigOperators
def selectedWeight (D : ℕ) (S P : Finset ℕ) : ℕ :=
  ∑ d∈P,if d∈S then D/d else 0

theorem selectedWeight_insert (D : ℕ) (S P : Finset ℕ) (d : ℕ) (hd : d∉P) :
    selectedWeight D S (insert d P)=selectedWeight D S P+(if d∈S then D/d else 0) := by
  unfold selectedWeight
  rw [Finset.sum_insert hd,add_comm]

/-- Stepwise certificate for arbitrary orders using the actual prefix
weight and exact gap-mask invariant. -/
theorem actual_step_survives (D A B d k l : ℕ) (P Q S : Finset ℕ)
    (force : Bool) (R : List CutMaskState)
    (hD : 0<D) (hA : 0<A) (hB : 0<B) (hd : 0<d) (hAd : A∣D) (hBd : B∣D) (hdd : d∣D)
    (hdP : d∉P) (hdQ : d∈Q)
    (hk : k*(D/A)=selectedWeight D S P)
    (hl : l*(D/B)=selectedWeight D S (insert d P))
    (hbound : l≤B) (hforce : force=true→d∈S)
    (hgap : ∀ u∈P,∀ v∈Q,(u+1=v∨v+1=u)→u∈S∨v∈S)
    (hR : (k,futureRequired P Q S)∈R) :
    (l,futureRequired (insert d P) (Q.erase d) S)∈oneSiteCarry A B d (neighborsIn d (Q.erase d)) force R := by
  apply (oneSiteCarry_mem A B d _ force R _ hA hd).mpr
  refine ⟨(k,futureRequired P Q S),hR,decide (d∈S),?_,?_,?_,hbound⟩
  · intro h;simpa using hforce h
  · exact futureRequired_update P Q S d hdQ hgap
  · apply cleared_site_transition D A B d k l (selectedWeight D S P) _ hD hA hB hd hAd hBd hdd hk
    rw [hl,selectedWeight_insert D S P d hdP]
    simp
#print axioms actual_step_survives
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- The cut grid certificate is an integer common divisor of selected
weights on both sides. This proves existence of the actual state. -/
theorem actual_grid_numerator (D G : ℕ) (S P Q : Finset ℕ)
    (hD : 0<D) (hG : 0<G) (hGD : G∣D)
    (hP : ∀ i∈P,D/G∣D/i) (hQ : ∀ i∈Q,D/G∣D/i)
    (ht : selectedWeight D S P+selectedWeight D S Q=D) :
    ∃ k : ℕ,k≤G∧k*(D/G)=selectedWeight D S P := by
  have hh : D/G∣selectedWeight D S P := by
    unfold selectedWeight
    apply Finset.dvd_sum
    intro i hi
    split
    · exact hP i hi
    · exact dvd_zero _
  obtain ⟨k,hk⟩ := hh
  have hp : 0<D/G := Nat.div_pos (Nat.le_of_dvd hD hGD) hG
  have hmul : G*(D/G)=D := Nat.mul_div_cancel' hGD
  have hle : k*(D/G)≤G*(D/G) := by rw [mul_comm k,←hk,hmul];omega
  exact ⟨k,(Nat.le_of_mul_le_mul_right hle hp),by simpa [mul_comm] using hk.symm⟩

/-- More useful cut certificate: prefix and suffix may have different
divisors, whose lcm equals the quantum D/G. -/
theorem actual_grid_numerator_two (D G A B : ℕ) (S P Q : Finset ℕ)
    (hD : 0<D) (hG : 0<G) (hGD : G∣D)
    (hP : ∀ i∈P,A∣D/i) (hQ : ∀ i∈Q,B∣D/i)
    (hBD : B∣D) (he : A.lcm B=D/G)
    (ht : selectedWeight D S P+selectedWeight D S Q=D) :
    ∃ k : ℕ,k≤G∧k*(D/G)=selectedWeight D S P := by
  have h := cleared_cut_finset D A B P Q (fun i=>if i∈S then D/i else 0)
    (fun i hi=>by split <;> simp [hP i hi])
    (fun i hi=>by split <;> simp [hQ i hi]) hBD ht
  rw [he] at h
  change D/G∣selectedWeight D S P at h
  obtain ⟨k,hk⟩ := h
  have hp : 0<D/G := Nat.div_pos (Nat.le_of_dvd hD hGD) hG
  have hmul : G*(D/G)=D := Nat.mul_div_cancel' hGD
  have hle : k*(D/G)≤G*(D/G) := by rw [mul_comm k,←hk,hmul];omega
  exact ⟨k,(Nat.le_of_mul_le_mul_right hle hp),by simpa [mul_comm] using hk.symm⟩
#print axioms actual_grid_numerator_two
end Erdos287

namespace Erdos287
/-- Global induction for an actual subset and a certified sequence
of cut grids. This is the mathematical soundness bridge: all local
grid numerator witnesses and the required-mask invariant are enforced. -/
def checkedSchedule (D : ℕ) (S P Q : Finset ℕ) (R : List SiteInstruction) : Prop :=
  match R with
  | []=> Q=∅
  | (A,B,d,N,f)::rest =>
    0<A∧0<B∧0<d∧A∣D∧B∣D∧d∣D∧d∉P∧d∈Q∧
    N=neighborsIn d (Q.erase d)∧(f=true→d∈S)∧
    (∃ k : ℕ,k≤B∧k*(D/B)=selectedWeight D S (insert d P))∧
    (match rest with | []=>B=1 | (C,_,_,_,_)::_=>C=B)∧
    checkedSchedule D S (insert d P) (Q.erase d) rest

theorem schedule_actual_survives (D : ℕ) (S P Q : Finset ℕ) (T : List SiteInstruction)
    (R : List CutMaskState) (A k : ℕ)
    (hD : 0<D)
    (ht : checkedSchedule D S P Q T)
    (hA : match T with | []=>A=1 | (C,_,_,_,_)::_=>C=A)
    (hk : k*(D/A)=selectedWeight D S P)
    (hgap : ∀ u v : ℕ,(u+1=v∨v+1=u)→u∈S∨v∈S∨u∉P∪Q∨v∉P∪Q)
    (hP : Disjoint P Q)
    (hs : S⊆P∪Q)
    (hmass : selectedWeight D S (P∪Q)=D)
    (hR : (k,futureRequired P Q S)∈R) :
    ((1,∅):CutMaskState)∈runSiteSteps R T := by
  induction T generalizing P Q R A k with
  | nil=>
    change Q=∅ at ht
    subst Q
    change A=1 at hA
    subst A
    simp only [Finset.union_empty] at hmass
    rw [Nat.div_one,hmass] at hk
    have hk1 : k=1 := by
      apply Nat.eq_of_mul_eq_mul_right hD
      simpa using hk
    subst k
    simpa [futureRequired,runSiteSteps] using hR
  | cons t T ih=>
    rcases t with ⟨C,B,d,N,f⟩
    change C=A at hA
    subst C
    obtain ⟨hApos,hB,hd,hAd,hBd,hdd,hdP,hdQ,hN,hf,hn,hnext,hrest⟩ := ht
    obtain ⟨l,hl,hlw⟩ := hn
    have hcross : ∀ u∈P,∀ v∈Q,(u+1=v∨v+1=u)→u∈S∨v∈S := by
      intro u hu v hv h
      rcases hgap u v h with hu'|hv'|hu'|hv'
      · exact Or.inl hu'
      · exact Or.inr hv'
      · exact False.elim (hu' (Finset.mem_union_left _ hu))
      · exact False.elim (hv' (Finset.mem_union_right _ hv))
    subst N
    have hw := actual_step_survives D A B d k l P Q S f R hD hApos hB hd hAd hBd hdd
      hdP hdQ hk hlw hl hf hcross hR
    have hunion : insert d P∪Q.erase d=P∪Q := by
      ext e
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
      by_cases he : e=d
      · subst e;simp [hdQ]
      · simp [he]
    have hdis : Disjoint (insert d P) (Q.erase d) := by
      rw [Finset.disjoint_left]
      intro e he hq
      rcases Finset.mem_insert.mp he with rfl|hp
      · exact (Finset.ne_of_mem_erase hq) rfl
      · exact Finset.disjoint_left.mp hP hp (Finset.mem_of_mem_erase hq)
    rw [runSiteSteps_cons]
    apply ih (insert d P) (Q.erase d) _ B l hrest (by cases T <;> exact hnext) hlw _ hdis _ _ hw
    · simpa [hunion] using hgap
    · simpa [hunion] using hs
    · simpa [hunion] using hmass
#print axioms schedule_actual_survives
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- Independently checkable certificate for each cut: the lcm of the
prefix and suffix weight divisors gives D/B. No assumptions on selected
numerators are stored. -/
def certifiedSchedule (D a b : ℕ) (P Q : Finset ℕ) (T : List SiteInstruction) : Prop :=
  match T with
  | []=>Q=∅
  | (A,B,d,N,f)::rest =>
    0<A∧0<B∧0<d∧A∣D∧B∣D∧d∣D∧d∉P∧d∈Q∧
    N=neighborsIn d (Q.erase d)∧(f=true→d=a∨d=b)∧
    (∃ U V : ℕ,(∀ i∈insert d P,U∣D/i)∧
      (∀ i∈Q.erase d,V∣D/i)∧V∣D∧U.lcm V=D/B)∧
    (match rest with | []=>B=1 | (C,_,_,_,_)::_=>C=B)∧
    certifiedSchedule D a b (insert d P) (Q.erase d) rest

theorem certified_to_checked (D a b : ℕ) (S P Q : Finset ℕ) (T : List SiteInstruction)
    (hD : 0<D) (ha : a∈S) (hb : b∈S)
    (h : certifiedSchedule D a b P Q T) (hdis : Disjoint P Q)
    (hmass : selectedWeight D S (P∪Q)=D) :
    checkedSchedule D S P Q T := by
  induction T generalizing P Q with
  | nil=>exact h
  | cons t T ih=>
    rcases t with ⟨A,B,d,N,f⟩
    obtain ⟨hA,hB,hd,hAd,hBd,hdd,hdP,hdQ,hN,hf,hc,hnext,hrest⟩ := h
    have hunion : insert d P∪Q.erase d=P∪Q := by
      ext e
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
      by_cases he : e=d
      · subst e;simp [hdQ]
      · simp [he]
    have hdis' : Disjoint (insert d P) (Q.erase d) := by
      rw [Finset.disjoint_left]
      intro e he hq
      rcases Finset.mem_insert.mp he with rfl|hp
      · exact (Finset.ne_of_mem_erase hq) rfl
      · exact Finset.disjoint_left.mp hdis hp (Finset.mem_of_mem_erase hq)
    obtain ⟨U,V,hU,hV,hVD,he⟩ := hc
    have hmass' : selectedWeight D S (insert d P)+selectedWeight D S (Q.erase d)=D := by
      unfold selectedWeight
      rw [←Finset.sum_union hdis']
      simpa [selectedWeight,hunion] using hmass
    have hnum := actual_grid_numerator_two D B U V S (insert d P) (Q.erase d)
      hD hB hBd hU hV hVD he hmass'
    refine ⟨hA,hB,hd,hAd,hBd,hdd,hdP,hdQ,hN,?_,hnum,hnext,?_⟩
    · intro hh;rcases hf hh with he|he <;> simp [he,ha,hb]
    · exact ih (insert d P) (Q.erase d) hrest hdis' (by rwa [hunion])
#print axioms certified_to_checked
end Erdos287

namespace Erdos287
open scoped BigOperators
theorem certified_excludes (D a b : ℕ) (S : Finset ℕ) (T : List SiteInstruction)
    (hD : 0<D) (ha : a∈S) (hb : b∈S) (hs : S⊆Finset.Icc a b)
    (h : certifiedSchedule D a b ∅ (Finset.Icc a b) T)
    (hstart : match T with | []=>True | (C,_,_,_,_)::_=>C=1)
    (hg : ∀ d,a≤d→d<b→d∈S∨d+1∈S)
    (hm : selectedWeight D S (Finset.Icc a b)=D)
    (hno : ¬(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] T)) : False := by
  have hchecked := certified_to_checked D a b S ∅ (Finset.Icc a b) T hD ha hb h
    (by simp) (by simpa using hm)
  apply hno
  apply schedule_actual_survives D S ∅ (Finset.Icc a b) T [(0,∅)] 1 0 hD hchecked
  · cases T <;> simpa using hstart
  · simp [selectedWeight]
  · intro u v he
    by_cases hu : u∈Finset.Icc a b
    · by_cases hv : v∈Finset.Icc a b
      · have hu' := Finset.mem_Icc.mp hu
        have hv' := Finset.mem_Icc.mp hv
        rcases he with h|h
        · subst v
          exact (hg u hu'.1 (by omega)).elim Or.inl (fun hv=>Or.inr (Or.inl hv))
        · subst u
          exact (hg v hv'.1 (by omega)).elim (fun hv=>Or.inr (Or.inl hv)) Or.inl
      · simp [hv]
    · simp [hu]
  · simp
  · simpa using hs
  · simpa using hm
  · simp [futureRequired]

#print axioms certified_excludes
end Erdos287

namespace Erdos287
def coverCheck (D U : ℕ) (P : Finset ℕ) : Bool :=
  decide (∀ i∈P,U∣D/i)

theorem coverCheck_sound (D U : ℕ) (P : Finset ℕ) (h : coverCheck D U P=true) :
    ∀ i∈P,U∣D/i := by
  exact of_decide_eq_true h

def nextGridCheck (B : ℕ) (T : List SiteInstruction) : Bool :=
  match T with | []=>decide (B=1) | (C,_,_,_,_)::_=>decide (C=B)

theorem nextGridCheck_sound (B : ℕ) (T : List SiteInstruction) (h : nextGridCheck B T=true) :
    (match T with | []=>B=1 | (C,_,_,_,_)::_=>C=B) := by
  cases T with
  | nil=>exact of_decide_eq_true h
  | cons t T=>rcases t with ⟨C,D,d,N,f⟩;exact of_decide_eq_true h

def certificateCheck (D a b : ℕ) (P Q : Finset ℕ) (T : List SiteInstruction)
    (Covers : List (ℕ×ℕ)) : Bool :=
  match T,Covers with
  | [],[]=>decide (Q=∅)
  | (A,B,d,N,f)::rest,(U,V)::tail =>
    decide (0<A∧0<B∧0<d∧A∣D∧B∣D∧d∣D∧d∉P∧d∈Q∧
      N=neighborsIn d (Q.erase d)∧(f=true→d=a∨d=b)∧V∣D∧U.lcm V=D/B) &&
    coverCheck D U (insert d P) && coverCheck D V (Q.erase d) &&
    nextGridCheck B rest &&
    certificateCheck D a b (insert d P) (Q.erase d) rest tail
  | _,_=>false

theorem certificateCheck_sound (D a b : ℕ) (P Q : Finset ℕ) (T : List SiteInstruction)
    (Covers : List (ℕ×ℕ)) (h : certificateCheck D a b P Q T Covers=true) :
    certifiedSchedule D a b P Q T := by
  induction T generalizing P Q Covers with
  | nil=>cases Covers <;> simpa [certificateCheck,certifiedSchedule] using h
  | cons t T ih=>
    cases Covers with
    | nil=>simp [certificateCheck] at h
    | cons uv Covers=>
      rcases t with ⟨A,B,d,N,f⟩
      rcases uv with ⟨U,V⟩
      simp only [certificateCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hc,hU⟩,hV⟩,hnext⟩,hrest⟩ := h
      obtain ⟨hA,hB,hd,hAd,hBd,hdd,hdP,hdQ,hN,hf,hVD,he⟩ := hc
      exact ⟨hA,hB,hd,hAd,hBd,hdd,hdP,hdQ,hN,hf,
        ⟨U,V,coverCheck_sound D U _ hU,coverCheck_sound D V _ hV,hVD,he⟩,
        (by cases T <;> exact nextGridCheck_sound _ _ hnext),ih _ _ _ hrest⟩
#print axioms certificateCheck_sound
end Erdos287
