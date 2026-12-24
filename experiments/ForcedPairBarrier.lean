module
public import UniformPatternFamily
public import Mathlib.Tactic.NormNum.Prime
public import ForcedOmissionEntropy
public import CofactorCoverage
public import GapRangeSecant
@[expose] public section
namespace Erdos287

/-- An adjacent omitted pair close to the endpoint gives a
very elementary exclusion: any surviving list must start after
the pair, and even selecting every remaining integer falls short. -/
theorem near_end_omission_pair (xs : List Nat) (b M : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (he : numer xs=denom xs) (hM : M∈xs)
    (hmax : ∀ d∈xs,d≤M)
    (hlo : b+1≤M) (hhi : M≤2*b+2)
    (hb : b∉xs) (hb1 : b+1∉xs) : False := by
  have hr : b+1<M := by
    by_contra h
    have e : b+1=M := by omega
    exact hb1 (e.symm ▸ hM)
  have hafter : ∀ d∈xs,b+1<d := by
    intro d hd
    by_contra h
    have h' : d<b := by
      have hd0 : d≠b := fun e=>hb (e ▸ hd)
      have hd1 : d≠b+1 := fun e=>hb1 (e ▸ hd)
      omega
    exact no_internal_two_omissions xs b hg ⟨d,hd,h'⟩ ⟨M,hM,hr⟩ hb hb1
  let D := denom xs
  have hD : 0<D := denom_pos xs hpos
  have hdvd : ∀ d∈xs,d∣D := by
    dsimp [D]
    clear hafter hmax hM hb hb1 hg he hlo hhi hpos hr hD
    induction xs with
    | nil => simp
    | cons a A ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl|h
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (ih d h) a
  have hsum := sum_div_eq_of_cleared D xs hpos hdvd he
  have hmem : ∀ d∈xs,d∈List.range' (b+2) (M-b-1) := by
    intro d hd
    have h1:=hafter d hd
    have h2:=hmax d hd
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have hdom := weighted_domination (fun d=>D/d) xs _ (smallGaps_nodup xs hg) hmem
  have hbnd : ((List.range' (b+2) (M-b-1)).map (fun d=>D/d)).sum≤
      (M-b-1)*(D/(b+2)) := by
    let R := List.range' (b+2) (M-b-1)
    have h : ∀ d∈R,D/d≤D/(b+2) := fun d hd=>
      Nat.div_le_div_left (List.mem_range'_1.mp hd).1 (by omega)
    have hh : ∀ L : List Nat,(∀ d∈L,D/d≤D/(b+2))→
        (L.map (fun d=>D/d)).sum≤L.length*(D/(b+2)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        have ht:=ih (fun x hx=>hL x (by simp [hx]))
        have hd:=hL d (by simp)
        omega
    simpa [R] using hh R h
  rw [hsum] at hdom
  have hdiv : (D/(b+2))*(b+2)≤D := Nat.div_mul_le_self _ _
  have hlt : (M-b-1)*(D/(b+2))<D := by
    by_cases hz : D/(b+2)=0
    · simp [hz,hD]
    · have hp : 0<D/(b+2) := Nat.pos_of_ne_zero hz
      have hv : M-b-1<b+2 := by omega
      have hh := Nat.mul_lt_mul_of_pos_right hv hp
      exact hh.trans_le (by simpa [Nat.mul_comm] using hdiv)
  exact (not_lt_of_ge (hdom.trans hbnd)) hlt
#print axioms near_end_omission_pair
end Erdos287

namespace Erdos287
/-- Reusable row certificate on arbitrary cofactor intervals;
certification only needs to exclude the targeted cofactor,
not require every zero subset to be empty. -/
theorem uniform_cofactor_omit (xs : List Nat) (p t a n A c : Nat)
    (hp : p.Prime) (hweight : ∀ k∈List.range' a n,k∣A)
    (cert : ∀ ks∈choices (List.range' a n), (ks.map (fun k=>A/k)).sum%p=0→c∉ks)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,a*p^(t+1)≤d) (hhi : ∀ d∈xs,d<(a+n)*p^(t+1)) :
    p^(t+1)*c∉xs := by
  let H := p^(t+1)
  have hH : 0<H := Nat.pow_pos hp.pos
  have hs := quotientRow_sublist xs H a n hH hg hlo hhi
  have hcon := top_layer_congruence p t A xs hp.one_lt
    (by intro r hr h1 h2;rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      apply hweight
      exact hs.subset (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩))
  have hmod : ((quotientRow xs H).map (fun k=>A/k)).sum%p=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def,H] using hcon
  have hnot := cert _ (mem_choices_of_sublist hs) hmod
  intro hd
  exact hnot ((quotientRow_mem xs H c hH).mpr hd)

/-- A pair of independently certified omissions close to the
endpoint works with an arbitrary lower bound on the list. -/
theorem forced_pair_near_end (xs : List Nat)
    (p q u v a b n k A B : Nat)
    (hp : p.Prime) (hq : q.Prime)
    (hweightP : ∀ c∈List.range' a n,c∣A)
    (hweightQ : ∀ c∈List.range' b k,c∣B)
    (certP : ∀ ks∈choices (List.range' a n),(ks.map (fun c=>A/c)).sum%p=0→u∉ks)
    (certQ : ∀ ks∈choices (List.range' b k),(ks.map (fun c=>B/c)).sum%q=0→v∉ks)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hloP : ∀ d∈xs,a*p≤d) (hhiP : ∀ d∈xs,d<(a+n)*p)
    (hloQ : ∀ d∈xs,b*q≤d) (hhiQ : ∀ d∈xs,d<(b+k)*q)
    (M : Nat) (hM : M∈xs) (hmax : ∀ d∈xs,d≤M)
    (hpair : p*u+1=q*v) (hlo : p*u+1≤M) (hhi : M≤2*(p*u)+2) : False := by
  have hP := uniform_cofactor_omit xs p 0 a n A u hp hweightP certP hg hpos he
    (by simpa using hloP) (by simpa using hhiP)
  have hQ := uniform_cofactor_omit xs q 0 b k B v hq hweightQ certQ hg hpos he
    (by simpa using hloQ) (by simpa using hhiQ)
  apply near_end_omission_pair xs (p*u) M hg hpos he hM hmax hlo hhi
  · simpa using hP
  · rw [hpair];simpa using hQ

#print axioms uniform_cofactor_omit
#print axioms forced_pair_near_end
end Erdos287
namespace Erdos287
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem forced_pair_million (xs : List Nat) (M : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hM : M∈xs) (hmax : ∀ d∈xs,d≤M)
    (hMlo : 999959≤M) (hMhi : M≤1000000) : False := by
  -- For all cofactors of p=499979, the possible interval starts at one.
  -- q=999959 has only cofactor one. We do not actually need the
  -- 333333 lower bound: use zero as the beginning and omit via
  -- certificate of initial positive cofactors instead.
  have hp : Nat.Prime 499979 := by norm_num
  have hq : Nat.Prime 999959 := by norm_num
  have hP := absent_of_initial_cofactor_residue 499979 0 2 2 2 xs hp.one_lt
    (by intro r hr h1 h2;rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega)
    hg hpos he (by intro d hd;have :=hmax d hd;norm_num;omega)
    (by decide +kernel) (by decide +kernel)
  have hQ := absent_of_initial_cofactor_residue 999959 0 1 1 1 xs hq.one_lt
    (by intro r hr h1 h2;rcases (Nat.dvd_prime hq).mp hr with h|h <;> omega)
    hg hpos he (by intro d hd;have :=hmax d hd;norm_num;omega)
    (by decide +kernel) (by decide +kernel)
  apply near_end_omission_pair xs 999958 M hg hpos he hM hmax hMlo (by omega)
  · simpa using hP
  · simpa using hQ
#print axioms forced_pair_million
end Erdos287

namespace Erdos287
/-- Endpoint-near pair excludes a whole range of largest
denominators provided the omission certificates hold up to U. -/
theorem near_end_interval (xs : List Nat) (b L U M : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hM : M∈xs) (hmax : ∀ d∈xs,d≤M)
    (hlo : L≤M) (hhi : M≤U)
    (hL : b+1≤L) (hU : U≤2*b+2)
    (hb : b∉xs) (hb1 : b+1∉xs) : False :=
  near_end_omission_pair xs b M hg hpos he hM hmax (hL.trans hlo) (hhi.trans hU) hb hb1

/-- If a set of omitted sites has no adjacent pair in an
interval, its cardinality is at most half the length rounded
up. This elementary packing is a necessary condition for a
hypothetical surviving local block. -/
theorem omitted_pair_packing (U F : Finset Nat) (hF : F⊆U)
    (hN : ∀ a∈F,a+1∈U) (hI : GapIndependent F) :
    2*F.card≤U.card := by
  classical
  let G := F.image (fun a=>a+1)
  have hG : G⊆U := by
    intro n hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
    exact hN a ha
  have hd : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro n hn hm
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hm
    exact hI a ha n hn he
  have hcard : G.card=F.card := by
    exact Finset.card_image_of_injective _ (fun a b hab=>by omega)
  have h := Finset.card_le_card (Finset.union_subset hF hG)
  rw [Finset.card_union_of_disjoint hd,hcard] at h
  omega
#print axioms near_end_interval
#print axioms omitted_pair_packing
end Erdos287

namespace Erdos287
/-- A second-moment-free lower bound on the count of adjacent
omitted pairs, using only their total occupancy. This doesn't
help when the omitted fraction is below 1/2, but it gives a
precise criterion for any future mass/density theorem. -/
theorem omission_edge_count_bound (U F : Finset Nat)
    (hF : F⊆U) (hN : ∀ a∈F,a+1∈U) :
    2*F.card≤U.card+(F∩F.image (fun a=>a+1)).card := by
  classical
  let G := F.image (fun a=>a+1)
  have hG : G⊆U := by
    intro n hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hn
    exact hN a ha
  have hc : G.card=F.card := by
    exact Finset.card_image_of_injective _ (fun a b hab=>by omega)
  have h := Finset.card_union_add_card_inter F G
  have hu := Finset.card_le_card (Finset.union_subset hF hG)
  rw [hc] at h
  change 2*F.card≤U.card+(F∩G).card
  omega
#print axioms omission_edge_count_bound
end Erdos287

namespace Erdos287
/-- Sliding coverage: if every integer in a range has a
certified omitted neighbor pair no farther than half its
distance from zero, then no sum-one small-gap list can end
in that range. This cleanly identifies the missing global
number-theory condition. -/
theorem forced_pair_cover_range (L U : Nat)
    (cover : ∀ M, L≤M→M≤U→
      ∃ b, b+1≤M ∧ M≤2*b+2 ∧
        ∀ xs : List Nat,smallGaps xs→(∀ d∈xs,0<d)→numer xs=denom xs→
          (∀ d∈xs,d≤M)→b∉xs ∧ b+1∉xs) :
    ∀ xs : List Nat, ∀ M, L≤M→M≤U→M∈xs→(∀ d∈xs,d≤M)→
        smallGaps xs→(∀ d∈xs,0<d)→numer xs=denom xs→False := by
  intro xs M hL hU hM hmax hg hp he
  obtain ⟨b,h1,h2,homit⟩ := cover M hL hU
  obtain ⟨hb,hb1⟩ := homit xs hg hp he hmax
  exact near_end_omission_pair xs b M hg hp he hM hmax h1 h2 hb hb1
#print axioms forced_pair_cover_range
end Erdos287

namespace Erdos287
/-- A general certificate from two initial cofactor tables
has no lower-bound assumption at all. It applies to any
endpoint in a near-end interval. -/
theorem initial_pair_near_end (xs : List Nat) (p q u v A B k l M : Nat)
    (hp : p.Prime) (hq : q.Prime)
    (hpmax : ∀ d∈xs,d<(k+1)*p)
    (hqmax : ∀ d∈xs,d<(l+1)*q)
    (hpweight : ∀ c∈List.range' 1 k,c∣A)
    (hqweight : ∀ c∈List.range' 1 l,c∣B)
    (hpcrt : ∀ ks∈choices (List.range' 1 k),p∣(ks.map (fun c=>A/c)).sum→u∉ks)
    (hqcrt : ∀ ks∈choices (List.range' 1 l),q∣(ks.map (fun c=>B/c)).sum→v∉ks)
    (hpair : p*u+1=q*v)
    (hg : smallGaps xs) (hp' : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hM : M∈xs) (hmax : ∀ d∈xs,d≤M)
    (hlo : p*u+1≤M) (hhi : M≤2*(p*u)+2) : False := by
  have hP := absent_of_initial_cofactor_residue p 0 A u k xs hp.one_lt
    (by intro r hr h1 h2;rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega)
    hg hp' he (by simpa using hpmax) hpweight hpcrt
  have hQ := absent_of_initial_cofactor_residue q 0 B v l xs hq.one_lt
    (by intro r hr h1 h2;rcases (Nat.dvd_prime hq).mp hr with h|h <;> omega)
    hg hp' he (by simpa using hqmax) hqweight hqcrt
  apply near_end_omission_pair xs (p*u) M hg hp' he hM hmax hlo hhi
  · simpa using hP
  · rw [hpair];simpa using hQ
#print axioms initial_pair_near_end
end Erdos287
