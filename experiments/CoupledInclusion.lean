module
public import ExceptionCounting
public import Mathlib.Data.Finset.Image
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- Two required sites on a single prime-power row place two constraints
    on the same modular sum, even if each is separately viable. -/
theorem forbidden_pair_on_row (p t A c e : Nat) (xs : List Nat) (cs : Finset Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d)
    (hnd : xs.Nodup) (he : numer xs=denom xs)
    (hrow : ∀ d∈xs,p^(t+1)∣d→d/p^(t+1)∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hcert : ∀ s∈cs.powerset,c∈s→e∈s→¬p∣(∑ j∈s,A/j)) :
    p^(t+1)*c∈xs → p^(t+1)*e∉xs := by
  intro hc he'
  let H := p^(t+1)
  let ks := (xs.filter (fun d=>decide (H∣d))).map (fun d=>d/H)
  let s := ks.toFinset
  have hsub : s⊆cs := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    obtain ⟨hd',hdv⟩ := List.mem_filter.mp hd
    exact hrow d hd' (of_decide_eq_true hdv)
  have hn : ks.Nodup := by
    apply List.Nodup.map_on _ (hnd.filter _)
    intro d hd e he' h
    have hdd := of_decide_eq_true (List.mem_filter.mp hd).2
    have hee := of_decide_eq_true (List.mem_filter.mp he').2
    change H∣d at hdd
    change H∣e at hee
    change d/H=e/H at h
    calc
      d = (d/H)*H := (Nat.div_mul_cancel hdd).symm
      _ = (e/H)*H := by rw [h]
      _ = e := Nat.div_mul_cancel hee
  have hprime : ∀ r, r∣p → 1<r → r<p → False := by
    intro r hr hr1 hrp
    rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega
  have hdiv := top_layer_congruence p t A xs hp.one_lt hprime hpos he
    (fun d hd hv=>hweights _ (hrow d hd hv))
  have hsum_aux : ∀ l : List Nat,l.Nodup→(∑ c∈l.toFinset,A/c)=(l.map (fun c=>A/c)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons b tail ih =>
      obtain ⟨hb,ht⟩ := List.nodup_cons.mp hl
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hb),ih ht]
      rfl
  have hm : ∀ j,H*j∈xs→j∈s := by
    intro j hj
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨H*j,List.mem_filter.mpr ⟨hj,decide_eq_true (Nat.dvd_mul_right _ _)⟩,
      Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)⟩
  apply hcert s (Finset.mem_powerset.mpr hsub) (hm c hc) (hm e he')
  rw [show (∑ c∈s,A/c) = (ks.map (fun c=>A/c)).sum from hsum_aux ks hn]
  simpa [ks,List.map_map,Function.comp_def,H] using hdiv

/-- The 13-row has two nonempty compatible choices; membership of both
    third and fifth positions is impossible, despite individual viability. -/
theorem thirteen_row_pair :
    ∀ s∈({1,2,3,4,5}:Finset Nat).powerset,3∈s→5∈s→
        ¬13∣(∑ j∈s,60/j) := by decide +kernel

theorem thirteen_individual_viability :
    ∀ j∈({1,2,3,4,5}:Finset Nat),
      ∃ s∈({1,2,3,4,5}:Finset Nat).powerset,j∈s∧13∣(∑ k∈s,60/k) := by
  decide +kernel

theorem thirteen_power_pair (t M : Nat) (xs : List Nat)
    (hpos : ∀ d∈xs,0<d) (hnd : xs.Nodup) (he : numer xs=denom xs)
    (hmax : ∀ d∈xs,d≤M) (hM : M<6*13^(t+1)) :
    13^(t+1)*3∈xs → 13^(t+1)*5∉xs := by
  apply forbidden_pair_on_row 13 t 60 3 5 xs {1,2,3,4,5} (by decide) hpos hnd he
  · intro d hd hdv
    have hQ : 0<13^(t+1) := by exact Nat.pow_pos (by decide)
    have hh := Nat.div_mul_cancel hdv
    have hD := hmax d hd
    have hc : 0<d/13^(t+1) := Nat.div_pos (Nat.le_of_dvd (hpos d hd) hdv) hQ
    have hc' : d/13^(t+1)<6 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right (13^(t+1)) h
      omega
    simp
    omega
  · decide
  · exact thirteen_row_pair

/-- An omission immediately before a retained endpoint or interior site
    forces that site; no need for two adjacent originally omitted sites. -/
theorem omission_forces_right (xs : List Nat) (a M n : Nat)
    (hg : smallGaps xs) (ha : a∈xs) (hM : M∈xs)
    (hal : a<n) (hnM : n+1≤M) (hn : n∉xs) : n+1∈xs := by
  by_cases h : n+1=M
  · simpa [h] using hM
  · by_contra hno
    exact no_internal_two_omissions xs n hg ⟨a,ha,hal⟩ ⟨M,hM,by omega⟩ hn hno

theorem thirteen_nonadjacent_omission_obstruction (t M a : Nat) (xs : List Nat)
    (hpos : ∀ d∈xs,0<d) (hnd : xs.Nodup) (he : numer xs=denom xs)
    (hmax : ∀ d∈xs,d≤M) (hM : M<6*13^(t+1))
    (hlo : 5*13^(t+1)≤M) (hg : smallGaps xs) (ha : a∈xs) (hm : M∈xs)
    (hal : a<3*13^(t+1)-1)
    (h1 : 3*13^(t+1)-1∉xs) (h2 : 5*13^(t+1)-1∉xs) : False := by
  have hQ : 0<13^(t+1) := by exact Nat.pow_pos (by decide)
  have hp1 := omission_forces_right xs a M (3*13^(t+1)-1) hg ha hm hal (by omega) h1
  have hp2 := omission_forces_right xs a M (5*13^(t+1)-1) hg ha hm (by omega) (by omega) h2
  have e1 : 3*13^(t+1)-1+1=13^(t+1)*3 := by omega
  have e2 : 5*13^(t+1)-1+1=13^(t+1)*5 := by omega
  rw [e1] at hp1
  rw [e2] at hp2
  exact thirteen_power_pair t M xs hpos hnd he hmax hM hp1 hp2


/-- The row restriction also includes the one-cofactor certificate as
    the diagonal c=e, so one implementation checks both types. -/
theorem forbidden_single_on_row (p t A c : Nat) (xs : List Nat) (cs : Finset Nat)
    (hp : p.Prime) (hpos : ∀ d∈xs,0<d)
    (hnd : xs.Nodup) (he : numer xs=denom xs)
    (hrow : ∀ d∈xs,p^(t+1)∣d→d/p^(t+1)∈cs)
    (hweights : ∀ c∈cs,c∣A)
    (hcert : ∀ s∈cs.powerset,c∈s→¬p∣(∑ j∈s,A/j)) :
    p^(t+1)*c∉xs := by
  intro h
  exact forbidden_pair_on_row p t A c c xs cs hp hpos hnd he hrow hweights
    (fun s hs hc _=>hcert s hs hc) h h

theorem omission_forces_left (xs : List Nat) (a M n : Nat)
    (hg : smallGaps xs) (ha : a∈xs) (hM : M∈xs)
    (hal : a≤n-1) (hnM : n<M) (hn : n∉xs) : n-1∈xs := by
  by_cases h : a=n-1
  · simpa [←h] using ha
  · by_contra hno
    have hp : n-1+1=n := by omega
    apply no_internal_two_omissions xs (n-1) hg ⟨a,ha,by omega⟩
      ⟨M,hM,by omega⟩ hno
    simpa [hp] using hn

theorem seven_row_pair :
    ∀ s∈({1,2,3,4}:Finset Nat).powerset,2∈s→3∈s→
        ¬7∣(∑ j∈s,12/j) := by decide +kernel

theorem seven_individual_viability :
    ∀ j∈({1,2,3,4}:Finset Nat),
      ∃ s∈({1,2,3,4}:Finset Nat).powerset,j∈s∧7∣(∑ k∈s,12/k) := by
  decide +kernel

/-- Concrete example using 13 and 11 to omit 13 and 22; neither
    of the two omissions is adjacent to the other. -/
theorem two_distant_omissions_28 (xs : List Nat) (a : Nat)
    (hpos : ∀ d∈xs,0<d) (hnd : xs.Nodup) (he : numer xs=denom xs)
    (hmax : ∀ d∈xs,d≤28) (hg : smallGaps xs) (ha : a∈xs)
    (hm : 28∈xs) (hal : a<13) : False := by
  have h13 : 13∉xs := by
    apply forbidden_single_on_row 13 0 2 1 xs {1,2} (by decide) hpos hnd he
    · intro d hd hv
      have h := hmax d hd
      have hpositive := hpos d hd
      simp only [Nat.zero_add,Nat.pow_one] at hv ⊢
      have hmul := Nat.div_mul_cancel hv
      simp
      omega
    · decide
    · decide +kernel
  have h22 : 22∉xs := by
    apply forbidden_single_on_row 11 0 2 2 xs {1,2} (by decide) hpos hnd he
    · intro d hd hv
      have h := hmax d hd
      have hpositive := hpos d hd
      simp only [Nat.zero_add,Nat.pow_one] at hv ⊢
      have hmul := Nat.div_mul_cancel hv
      simp
      omega
    · decide
    · decide +kernel
  have h14 := omission_forces_right xs a 28 13 hg ha hm hal (by decide) h13
  have h21 := omission_forces_left xs a 28 22 hg ha hm (by omega) (by decide) h22
  apply forbidden_pair_on_row 7 0 12 2 3 xs {1,2,3,4} (by decide) hpos hnd he _ _ seven_row_pair h14 h21
  · intro d hd hv
    have h := hmax d hd
    have hpositive := hpos d hd
    simp only [Nat.zero_add,Nat.pow_one] at hv ⊢
    have hmul := Nat.div_mul_cancel hv
    simp
    omega
  · decide

#print axioms two_distant_omissions_28
#print axioms seven_individual_viability

#print axioms forbidden_pair_on_row
#print axioms thirteen_individual_viability
#print axioms thirteen_nonadjacent_omission_obstruction
end Erdos287
