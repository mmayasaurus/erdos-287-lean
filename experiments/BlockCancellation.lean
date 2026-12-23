module
public import EndpointPrimeRecurrence
@[expose] public section
namespace Erdos287

/-- If just one selected denominator has the maximal p-power of the LCM,
    the corresponding prime cannot cancel in the reduced reciprocal sum. -/
theorem unique_top_prime_not_cancel (xs : List Nat) (p : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hunique : (xs.filter (fun d => decide (p^(listLCM xs).factorization p ∣ d))).length = 1)
    (_he : 0 < (listLCM xs).factorization p) :
    (unitSum xs).den.factorization p = (listLCM xs).factorization p := by
  let L := listLCM xs
  let E := L.factorization p
  let S := (xs.map (fun d => L/d)).sum
  have hL : 0 < L := listLCM_pos xs hpos
  have hd : ∀ d ∈ xs, d ∣ L := fun d h => dvd_listLCM xs d h
  have hweight : ∀ d ∈ xs, (L/d)%p ≠ 0 ↔ p^E ∣ d := by
    intro d hm
    have hd0 := (hpos d hm).ne'
    have hdiv : 0 < L/d := Nat.div_pos (Nat.le_of_dvd hL (hd d hm)) (hpos d hm)
    rw [show L/d%p ≠ 0 ↔ ¬ p ∣ L/d by rw [Nat.dvd_iff_mod_eq_zero], hp.dvd_iff_one_le_factorization hdiv.ne',
      hp.pow_dvd_iff_le_factorization hd0, Nat.factorization_div (hd d hm)]
    change ¬ 1 ≤ E - d.factorization p ↔ E ≤ d.factorization p
    omega
  have hfilter : ((xs.map (fun d => L/d)).filter (fun w => w%p != 0)).length = 1 := by
    rw [List.filter_map, List.length_map]
    convert hunique using 2
    apply List.filter_congr
    intro d hm
    change (L/d%p != 0) = decide (p^E ∣ d)
    by_cases h : p^E ∣ d
    · simp [h, (hweight d hm).2 h]
    · have hz : L/d%p = 0 := by by_contra hn; exact h ((hweight d hm).1 hn)
      simp [h,hz]
  have hS : S % p ≠ 0 := single_nonzero_residue p _ hfilter
  have hS' : ¬ p ∣ S := by rwa [Nat.dvd_iff_mod_eq_zero]
  have hsum : unitSum xs = Rat.divInt (S:Int) (L:Int) :=
    unitSum_of_common_multiple xs L hL hpos hd
  rw [hsum, Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat hL.ne', Rat.normalize_eq]
  change (L / S.gcd L).factorization p = E
  rw [Nat.factorization_div (Nat.gcd_dvd_right _ _)]
  have hz : (S.gcd L).factorization p = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    have hd' := Nat.dvd_of_factorization_pos h.ne'
    exact hS' (Nat.dvd_trans hd' (Nat.gcd_dvd_left _ _))
  change E - (S.gcd L).factorization p = E
  rw [hz,Nat.sub_zero]

/-- A prime power larger than the entire span cannot occur twice in a
    nodup block. Every such maximal prime power survives in the reduced sum. -/
theorem large_top_prime_survives (xs : List Nat) (a D p : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+D)
    (hlarge : D < p^(listLCM xs).factorization p)
    (he : 0 < (listLCM xs).factorization p) :
    (unitSum xs).den.factorization p = (listLCM xs).factorization p := by
  let q := p^(listLCM xs).factorization p
  have hqpos : 0 < q := Nat.pow_pos hp.pos
  have hL := listLCM_pos xs hpos
  have hqd : q ∣ listLCM xs := (hp.pow_dvd_iff_le_factorization hL.ne').2 (Nat.le_refl _)
  obtain ⟨u,hu,hqu⟩ := prime_power_lcm_member xs p _ hp he hpos hqd
  apply unique_top_prime_not_cancel xs p hp hpos _ he
  have hsingle : ∀ v ∈ xs, q ∣ v → v = u := by
    intro v hv hqv
    obtain ⟨i,hi⟩ := hqu
    obtain ⟨j,hj⟩ := hqv
    have hsu := hspan u hu
    have hsv := hspan v hv
    by_cases hlt : i < j
    · have hmul := Nat.mul_le_mul_left q (show i+1 ≤ j by omega)
      rw [Nat.mul_add, Nat.mul_one, ← hi, ← hj] at hmul
      omega
    · by_cases hgt : j < i
      · have hmul := Nat.mul_le_mul_left q (show j+1 ≤ i by omega)
        rw [Nat.mul_add, Nat.mul_one, ← hi, ← hj] at hmul
        omega
      · have e : i=j := by omega
        rw [hi,hj,e]
  let ys := xs.filter (fun d => decide (q ∣ d))
  have hyn : ys.Nodup := hn.filter _
  change q ∣ u at hqu
  have hym : u ∈ ys := by simp [ys,hu,hqu]
  have hyall : ∀ v ∈ ys, v = u := by
    intro v hv
    have hh := List.mem_filter.mp hv
    exact hsingle v hh.1 (of_decide_eq_true hh.2)
  have hy : ys = [u] := by
    cases hys : ys with
    | nil => rw [hys] at hym; simp at hym
    | cons v vs =>
      have hv := hyall v (by rw [hys]; simp)
      subst v
      rw [hys,List.nodup_cons] at hyn
      cases vs with
      | nil => rfl
      | cons w ws =>
        have hw := hyall w (by rw [hys]; simp)
        subst w
        exact (hyn.1 (by simp)).elim
  change ys.length = 1
  rw [hy]
  rfl

/-- In a split of a unit sum, prime powers larger than the suffix span
    must occur in the other part, with their full suffix exponent. -/
theorem split_large_top_prime_recurs (pre suf : List Nat) (a D p : Nat)
    (hp : p.Prime) (hpre : ∀ d ∈ pre, 0 < d)
    (hsuf : ∀ d ∈ suf, 0 < d) (hn : suf.Nodup)
    (hspan : ∀ d ∈ suf, a ≤ d ∧ d ≤ a+D)
    (hlarge : D < p^(listLCM suf).factorization p)
    (he : 0 < (listLCM suf).factorization p)
    (hsum : unitSum (pre++suf) = 1) :
    ∃ d ∈ pre, p^(listLCM suf).factorization p ∣ d := by
  have hsurvive := large_top_prime_survives suf a D p hp hsuf hn hspan hlarge he
  have hdiv : p^(listLCM suf).factorization p ∣ (unitSum suf).den := by
    apply (hp.pow_dvd_iff_le_factorization (unitSum suf).den_nz).2
    omega
  have hcover := reduced_den_divides_common_multiple pre (listLCM pre)
    (listLCM_pos pre hpre) hpre (fun d hd => dvd_listLCM pre d hd)
  rw [split_reduced_den_equal pre suf hsum] at hcover
  exact prime_power_lcm_member pre p _ hp he hpre (Nat.dvd_trans hdiv hcover)

/-- The amount of cancellation in a block divides the LCM of the
    positive integers up to the block's span. -/
theorem block_cancellation_loss (xs : List Nat) (a D : Nat)
    (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+D) :
    listLCM xs / (unitSum xs).den ∣ listLCM (List.range' 1 D) := by
  let L := listLCM xs
  let R := (unitSum xs).den
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hquot : 0 < L/R := Nat.div_pos (Nat.le_of_dvd hL hRL) (unitSum xs).den_pos
  have hval := (hp.pow_dvd_iff_le_factorization hquot.ne').1 hk
  rw [Nat.factorization_div hRL] at hval
  change k ≤ L.factorization p - R.factorization p at hval
  have hkd : k ≤ L.factorization p := by omega
  have he : 0 < L.factorization p := by omega
  have hsmall : p^(L.factorization p) ≤ D := by
    by_contra h
    have hf := large_top_prime_survives xs a D p hp hpos hn hspan (by change D < p^(L.factorization p); omega) he
    change R.factorization p = L.factorization p at hf
    omega
  have hpow : p^k ≤ D := (Nat.pow_le_pow_right hp.pos hkd).trans hsmall
  apply dvd_listLCM _
  apply List.mem_range'.2
  refine ⟨p^k-1, ?_, ?_⟩ <;> have := Nat.pow_pos (n:=k) hp.pos <;> omega

/-- A complete unit sum forces each block's LCM to divide the
    product of the complementary LCM and the span-dependent loss budget. -/
theorem split_lcm_loss_budget (pre suf : List Nat) (a D : Nat)
    (hpre : ∀ d ∈ pre, 0 < d) (hsuf : ∀ d ∈ suf, 0 < d)
    (hn : suf.Nodup)
    (hspan : ∀ d ∈ suf, a ≤ d ∧ d ≤ a+D)
    (hsum : unitSum (pre++suf) = 1) :
    listLCM suf ∣ listLCM pre * listLCM (List.range' 1 D) := by
  let L := listLCM suf
  let R := (unitSum suf).den
  have hL := listLCM_pos suf hsuf
  have hRL : R ∣ L := reduced_den_divides_common_multiple suf L hL hsuf
    (fun d hd => dvd_listLCM suf d hd)
  have hRpre : R ∣ listLCM pre := by
    change (unitSum suf).den ∣ listLCM pre
    rw [← split_reduced_den_equal pre suf hsum]
    exact reduced_den_divides_common_multiple pre _ (listLCM_pos pre hpre)
      hpre (fun d hd => dvd_listLCM pre d hd)
  have hLoss := block_cancellation_loss suf a D hsuf hn hspan
  have hprod := Nat.mul_dvd_mul hRpre hLoss
  change R*(L/R) ∣ _ at hprod
  rw [Nat.mul_comm R (L/R), Nat.div_mul_cancel hRL] at hprod
  exact hprod

/-- A cancellation at p requires at least two selected denominators
    to carry the maximal p-power in the LCM. -/
theorem cancellation_has_two_sites (xs : List Nat) (p : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hc : (unitSum xs).den.factorization p < (listLCM xs).factorization p) :
    ∃ d ∈ xs, ∃ e ∈ xs, d ≠ e ∧
      p^(listLCM xs).factorization p ∣ d ∧
      p^(listLCM xs).factorization p ∣ e := by
  let q := p^(listLCM xs).factorization p
  have hL := listLCM_pos xs hpos
  have hq : q ∣ listLCM xs := (hp.pow_dvd_iff_le_factorization hL.ne').2 (Nat.le_refl _)
  have hE : 0 < (listLCM xs).factorization p := by omega
  obtain ⟨d,hd,hdq⟩ := prime_power_lcm_member xs p _ hp hE hpos hq
  change q ∣ d at hdq
  refine ⟨d,hd,?_⟩
  by_contra h
  let ys := xs.filter (fun u => decide (q ∣ u))
  have hyn : ys.Nodup := hn.filter _
  have hym : d ∈ ys := by simp [ys,hd,hdq]
  have hall : ∀ u ∈ ys, u = d := by
    intro u hu
    have hm := List.mem_filter.mp hu
    by_contra hne
    exact h ⟨u,hm.1,Ne.symm hne,hdq,of_decide_eq_true hm.2⟩
  have hsingle : ys = [d] := by
    cases hys : ys with
    | nil => rw [hys] at hym; simp at hym
    | cons u us =>
      have hu := hall u (by rw [hys]; simp)
      subst u
      rw [hys,List.nodup_cons] at hyn
      cases us with
      | nil => rfl
      | cons v vs =>
        have hv := hall v (by rw [hys]; simp)
        subst v
        exact (hyn.1 (by simp)).elim
  have hlen : ys.length = 1 := by rw [hsingle]; rfl
  have hh := unique_top_prime_not_cancel xs p hp hpos hlen hE
  omega

/-- The loss budget can use only the actual distances between selected sites,
    not the entire set of integers up to the maximum span. -/
theorem block_cancellation_distance_budget (xs dist : List Nat)
    (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hcover : ∀ d ∈ xs, ∀ e ∈ xs, d ≠ e → max d e - min d e ∈ dist) :
    listLCM xs / (unitSum xs).den ∣ listLCM dist := by
  let L := listLCM xs
  let R := (unitSum xs).den
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hquot : 0 < L/R := Nat.div_pos (Nat.le_of_dvd hL hRL) (unitSum xs).den_pos
  have hval := (hp.pow_dvd_iff_le_factorization hquot.ne').1 hk
  rw [Nat.factorization_div hRL] at hval
  change k ≤ L.factorization p - R.factorization p at hval
  have hc : (unitSum xs).den.factorization p < (listLCM xs).factorization p := by
    change R.factorization p < L.factorization p
    omega
  obtain ⟨d,hd,e,he,hne,hqd,hqe⟩ := cancellation_has_two_sites xs p hp hpos hn hc
  have hpkq : p^k ∣ p^(listLCM xs).factorization p := by
    apply pow_dvd_pow
    change k ≤ L.factorization p
    omega
  have hpkd := Nat.dvd_trans hpkq hqd
  have hpke := Nat.dvd_trans hpkq hqe
  have hh : p^k ∣ max d e - min d e := by
    rcases Nat.le_total d e with h | h
    · rw [max_eq_right h,min_eq_left h]
      exact Nat.dvd_sub hpke hpkd
    · rw [max_eq_left h,min_eq_right h]
      exact Nat.dvd_sub hpkd hpke
  exact Nat.dvd_trans hh (dvd_listLCM dist _ (hcover d hd e he hne))

/-- A stronger loss budget uses the common divisors of the two sites
    where cancellation can occur. -/
theorem block_cancellation_gcd_budget (xs common : List Nat)
    (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hcover : ∀ d ∈ xs, ∀ e ∈ xs, d ≠ e → d.gcd e ∈ common) :
    listLCM xs / (unitSum xs).den ∣ listLCM common := by
  let L := listLCM xs
  let R := (unitSum xs).den
  have hL := listLCM_pos xs hpos
  have hRL : R ∣ L := reduced_den_divides_common_multiple xs L hL hpos
    (fun d hd => dvd_listLCM xs d hd)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hquot : 0 < L/R := Nat.div_pos (Nat.le_of_dvd hL hRL) (unitSum xs).den_pos
  have hval := (hp.pow_dvd_iff_le_factorization hquot.ne').1 hk
  rw [Nat.factorization_div hRL] at hval
  change k ≤ L.factorization p - R.factorization p at hval
  have hc : (unitSum xs).den.factorization p < (listLCM xs).factorization p := by
    change R.factorization p < L.factorization p
    omega
  obtain ⟨d,hd,e,he,hne,hqd,hqe⟩ := cancellation_has_two_sites xs p hp hpos hn hc
  have hpkq : p^k ∣ p^(listLCM xs).factorization p := by
    apply pow_dvd_pow
    change k ≤ L.factorization p
    omega
  have hpkd := Nat.dvd_trans hpkq hqd
  have hpke := Nat.dvd_trans hpkq hqe
  exact Nat.dvd_trans (Nat.dvd_gcd hpkd hpke) (dvd_listLCM common _ (hcover d hd e he hne))

#print axioms block_cancellation_gcd_budget
#print axioms block_cancellation_distance_budget
#print axioms cancellation_has_two_sites
#print axioms split_lcm_loss_budget
#print axioms block_cancellation_loss
#print axioms split_large_top_prime_recurs
#print axioms large_top_prime_survives
#print axioms unique_top_prime_not_cancel
end Erdos287
