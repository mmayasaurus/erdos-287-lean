module

public import DyadicCanonicalCarry

@[expose] public section


namespace Erdos287
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem scaled_odd_info (j a : Nat) (ha : a % 2 = 1) :
    padicValNat 2 (2^j*a) = j ∧ dyadicOddPart (2^j*a) = a := by
  have hv : padicValNat 2 (2^j*a) = j := by
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) (by omega), Nat.multiplicity_prime_pow,
      multiplicity_eq_zero_of_not_dvd (show ¬ 2 ∣ a by
        intro h
        have := Nat.mod_eq_zero_of_dvd h
        omega), Nat.add_zero]
  exact ⟨hv, by simp [dyadicOddPart,hv,Nat.mul_div_cancel_left _ (by positivity : 0 < 2^j)]⟩

/-- Below five times Q, where Q=2^j, Q and 3Q are paired;
the count one layer below Q is even. -/
theorem dyadic_narrow_carry (j : Nat) (xs : List Nat) (hj : 2 ≤ j)
    (hg : smallGaps xs) (hp : ∀ d ∈ xs, 0 < d)
    (hmax : ∀ d ∈ xs, d < 5*2^j)
    (he : numer xs = denom xs) :
    (2^j ∈ xs ↔ 3*2^j ∈ xs) ∧
      layerCount xs (fun d => decide (padicValNat 2 d = j-1)) % 2 =
        0 := by
  let Q := 2^j
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hpair := dyadic_first_third_together j (5*Q-1) (by omega) (by omega) xs hg hp he
    (fun d hd => by have := hmax d hd; change d < 5*Q at this; omega)
  have h2 : 2^(j+1) = 2*Q := by rw [pow_succ]; exact Nat.mul_comm _ _
  have hwide (d : Nat) (hd : d ∈ xs) : d < 4*2^(j+1) := by
    have h := hmax d hd
    change d < 5*Q at h
    rw [h2]
    omega
  have hclass (d : Nat) (hd : d ∈ xs) (hv : padicValNat 2 d = j) :
      (d = Q ∧ dyadicOddPart d = 1) ∨ (d = 3*Q ∧ dyadicOddPart d = 3) := by
    have hdiv := pow_multiplicity_dvd 2 d
    rw [← Nat.padicValNat_def, hv] at hdiv
    obtain ⟨a,rfl⟩ := hdiv
    have ha : a % 2 = 1 := by
      by_contra! hb
      apply pow_succ_multiplicity_not_dvd (p:=2) (show 2^j*a ≠ 0 by exact Nat.ne_of_gt (hp _ hd))
      rw [← Nat.padicValNat_def, hv,pow_succ]
      obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero (show a%2=0 by omega)
      exact ⟨b, by rw [hb]; ac_rfl⟩
    have hlt : a < 5 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=Q)
      rw [Nat.mul_comm Q 5]
      exact hmax _ hd
    have : a = 1 ∨ a = 3 := by omega
    have hu := (scaled_odd_info j a ha).2
    rcases this with rfl | rfl
    · left; exact ⟨by simp [Q],hu⟩
    · right; exact ⟨Nat.mul_comm _ _,hu⟩
  have count_singleton (p : Nat → Bool) (a : Nat)
      (hfilter : ∀ d ∈ xs, p d = true ↔ d = a) :
      layerCount xs p = if a ∈ xs then 1 else 0 := by
    classical
    unfold layerCount
    have hn := List.Pairwise.filter p (smallGaps_nodup _ hg)
    have hm (d : Nat) : d ∈ xs.filter p ↔ d ∈ (if a ∈ xs then [a] else []) := by
      rw [List.mem_filter]
      by_cases ha : a ∈ xs
      · simp only [ha,ite_true,List.mem_singleton]
        exact ⟨fun h => (hfilter d h.1).mp h.2, fun h => ⟨h ▸ ha,(hfilter d (h ▸ ha)).mpr h⟩⟩
      · simp only [ha,ite_false,List.not_mem_nil,iff_false]
        exact fun h => ha ((hfilter d h.1).mp h.2 ▸ h.1)
    have ho : (if a ∈ xs then [a] else []).Nodup := by split <;> simp
    have hlen := ((List.perm_ext_iff_of_nodup hn ho).mpr hm).length_eq
    by_cases hx : a ∈ xs <;> simpa [hx] using hlen
  have hqinfo : padicValNat 2 Q = j ∧ dyadicOddPart Q = 1 := by
    simpa [Q] using scaled_odd_info j 1 (by decide)
  have h3info : padicValNat 2 (3*Q) = j ∧ dyadicOddPart (3*Q) = 3 := by
    simpa [Q,Nat.mul_comm] using scaled_odd_info j 3 (by decide)
  have hpos := count_singleton (fun d => decide (j+1-padicValNat 2 d=1 ∧ dyadicOddPart d%4=1)) Q (by
    intro d hd
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      rcases hclass d hd (by omega) with h' | h' <;> omega
    · rintro rfl
      rw [hqinfo.1,hqinfo.2]
      omega)
  have hneg := count_singleton (fun d => decide (j+1-padicValNat 2 d=1 ∧ dyadicOddPart d%4=3)) (3*Q) (by
    intro d hd
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      rcases hclass d hd (by omega) with h' | h' <;> omega
    · rintro rfl
      rw [h3info.1,h3info.2]
      omega)
  have heq : (fun d => decide (j+1-padicValNat 2 d=2)) =
      (fun d => decide (padicValNat 2 d=j-1)) := by
    funext d
    have hh : j+1-padicValNat 2 d=2 ↔ padicValNat 2 d=j-1 := by omega
    simp [hh]
  have hcarry := dyadic_canonical_carry (j+1) xs (by omega) hg hp hwide he
  dsimp only at hcarry
  rw [hpos,hneg,heq,h2] at hcarry
  have hpairs : (Q ∈ xs ↔ 3*Q ∈ xs) := hpair.1
  refine ⟨hpairs, ?_⟩
  have ht : 2*Q ∉ xs := hpair.2.1
  by_cases hq : Q ∈ xs
  · have h3 := hpairs.mp hq
    simp [hq,h3,ht] at hcarry
    omega
  · have h3 : 3*Q ∉ xs := fun hm => hq (hpairs.mpr hm)
    simp [hq,h3,ht] at hcarry
    omega

/-- Below seven times R=2^j, an omitted odd multiple of R forces
the other two possible odd multiples to be selected together or not at all. -/
theorem dyadic_three_label_parity (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (hg : smallGaps xs) (hp : ∀ d ∈ xs, 0 < d)
    (hmax : ∀ d ∈ xs, d < 7*2^j) (he : numer xs = denom xs) :
    let b := fun a : Nat => if a*2^j ∈ xs then 1 else 0
    (b 1 + b 3 + b 5) % 2 = 0 := by
  let R := 2^j
  have hR : 0 < R := by dsimp [R]; positivity
  have hi : ∀ d ∈ xs, padicValNat 2 d=j ↔ d ∈ [R,3*R,5*R] := by
    intro d hd
    constructor
    · intro hv
      have hdiv := pow_multiplicity_dvd 2 d
      rw [← Nat.padicValNat_def, hv] at hdiv
      obtain ⟨a,rfl⟩ := hdiv
      have ha : a % 2 = 1 := by
        by_contra! hb
        apply pow_succ_multiplicity_not_dvd (p:=2) (Nat.ne_of_gt (hp _ hd))
        rw [← Nat.padicValNat_def, hv,pow_succ]
        obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero (show a%2=0 by omega)
        exact ⟨b, by rw [hb]; ac_rfl⟩
      have hlt : a < 7 := by
        apply Nat.lt_of_mul_lt_mul_left (a:=R)
        rw [Nat.mul_comm R 7]
        exact hmax _ hd
      have : a = 1 ∨ a = 3 ∨ a = 5 := by omega
      rcases this with rfl | rfl | rfl <;> simp [R,Nat.mul_comm]
    · intro hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl
      · simp [R, Nat.padicValNat_def]
      · simpa [R,Nat.mul_comm] using (scaled_odd_info j 3 (by decide)).1
      · simpa [R,Nat.mul_comm] using (scaled_odd_info j 5 (by decide)).1
  have caseN : ([R,3*R,5*R] : List Nat).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      not_false_eq_true,and_true,not_or]
    omega
  have hf := List.Pairwise.filter (fun d => decide (padicValNat 2 d = j)) (smallGaps_nodup _ hg)
  have hl := List.Pairwise.filter (fun d => decide (d ∈ xs)) caseN
  have hperm := (List.perm_ext_iff_of_nodup hf hl).mpr (by
    intro d
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨(hi d h.1).mp h.2,h.1⟩, fun h => ⟨h.2,(hi d h.2).mpr h.1⟩⟩)
  have hbound (d : Nat) (hd : d ∈ xs) : d < 5*2^(j+1) := by
    have h := hmax d hd
    change d < 7*R at h
    rw [pow_succ]
    change d < 5*(R*2)
    omega
  have heven := (dyadic_narrow_carry (j+1) xs (by omega) hg hp hbound he).2
  have hsub : j+1-1=j := by omega
  rw [hsub] at heven
  unfold layerCount at heven
  rw [hperm.length_eq] at heven
  change (([R,3*R,5*R].filter fun d => decide (d ∈ xs)).length)%2=0 at heven
  change ((if 1*R ∈ xs then 1 else 0)+(if 3*R ∈ xs then 1 else 0)+(if 5*R ∈ xs then 1 else 0))%2=0
  simp only [Nat.one_mul]
  by_cases h1 : R ∈ xs <;> by_cases h3 : 3*R ∈ xs <;> by_cases h5 : 5*R ∈ xs <;>
    simp [h1,h3,h5] at heven ⊢

/-- A previously excluded label at one scale makes the remaining two
labels equivalent, so an omission proof can transfer between scales. -/
theorem dyadic_transfer_without_first (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (hg : smallGaps xs) (hp : ∀ d ∈ xs, 0 < d)
    (hmax : ∀ d ∈ xs, d < 7*2^j) (he : numer xs = denom xs) (h0 : 2^j ∉ xs) :
    (3*2^j ∈ xs ↔ 5*2^j ∈ xs) := by
  have h := dyadic_three_label_parity j xs hj hg hp hmax he
  dsimp only at h
  simp only [Nat.one_mul,h0,ite_false,Nat.zero_add] at h
  by_cases h3 : 3*2^j ∈ xs <;> by_cases h5 : 5*2^j ∈ xs <;>
    simp [h3,h5] at h ⊢

#print axioms dyadic_transfer_without_first
#print axioms dyadic_three_label_parity
#print axioms dyadic_narrow_carry
end Erdos287
