module
public import BlockCancellation
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287

theorem congruent_pow_dvd_iff (a b p k m : Nat)
    (hk : k ≤ m) (h : Nat.ModEq (p^m) a b) :
    p^k ∣ a ↔ p^k ∣ b := by
  have hm := h.of_dvd (pow_dvd_pow p hk)
  constructor
  · intro ha
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr ha))
  · intro hb
    exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hb))

theorem congruent_factorization_below (a b p m : Nat)
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime)
    (hf : a.factorization p < m) (h : Nat.ModEq (p^m) a b) :
    a.factorization p = b.factorization p := by
  have hlow : p^(a.factorization p) ∣ a :=
    (hp.pow_dvd_iff_le_factorization ha.ne').2 (Nat.le_refl _)
  have hlowb := (congruent_pow_dvd_iff a b p _ m (by omega) h).1 hlow
  have hlowf := (hp.pow_dvd_iff_le_factorization hb.ne').1 hlowb
  have hup : ¬ p^(a.factorization p+1) ∣ b := by
    intro hd
    have hda := (congruent_pow_dvd_iff a b p _ m (by omega) h).2 hd
    have hj := (hp.pow_dvd_iff_le_factorization ha.ne').1 hda
    omega
  rw [hp.pow_dvd_iff_le_factorization hb.ne'] at hup
  omega

theorem congruent_cleared (xs : List Nat) (s m : Nat) (hs : m ∣ s) :
    Nat.ModEq m (denom xs) (denom (xs.map (·+s))) ∧
    Nat.ModEq m (numer xs) (numer (xs.map (·+s))) := by
  induction xs with
  | nil => exact ⟨Nat.ModEq.rfl,Nat.ModEq.rfl⟩
  | cons a xs ih =>
    have hm : Nat.ModEq m a (a+s) :=
      (Nat.ModEq.rfl.add (hs.zero_modEq_nat))
    constructor
    · exact hm.mul ih.1
    · exact ih.1.add (hm.mul ih.2)

theorem denom_factorization_bound (xs : List Nat) (p E : Nat)
    (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E) :
    (denom xs).factorization p ≤ xs.length * E := by
  induction xs with
  | nil => simp [denom]
  | cons a xs ih =>
    have ha := hpos a (by simp)
    have ht : ∀ d ∈ xs, 0 < d := fun d h => hpos d (by simp [h])
    have htail := ih ht (fun d h => hb d (by simp [h]))
    have hhead := hb a (by simp)
    rw [denom, Nat.factorization_mul ha.ne' (denom_pos xs ht).ne']
    change a.factorization p + (denom xs).factorization p ≤ (xs.length+1)*E
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem reduced_factorization_formula (xs : List Nat) (p : Nat)
    (hpos : ∀ d ∈ xs, 0 < d) :
    (unitSum xs).den.factorization p =
      (denom xs).factorization p - ((numer xs).gcd (denom xs)).factorization p := by
  rw [unitSum_divInt xs hpos, Rat.divInt_ofNat,
    ← Rat.normalize_eq_mkRat (denom_pos xs hpos).ne', Rat.normalize_eq]
  change ((denom xs)/((numer xs).gcd (denom xs))).factorization p = _
  rw [Nat.factorization_div (Nat.gcd_dvd_right _ _)]
  rfl

theorem congruent_gcd_valuation (u v x y p m : Nat)
    (hp : p.Prime) (hv : 0 < v) (hy : 0 < y)
    (huf : Nat.ModEq (p^m) u x) (hvf : Nat.ModEq (p^m) v y)
    (hbound : v.factorization p < m) :
    (u.gcd v).factorization p = (x.gcd y).factorization p := by
  have hg := Nat.gcd_pos_of_pos_right u hv
  have hg' := Nat.gcd_pos_of_pos_right x hy
  have hl := (Nat.factorization_prime_le_iff_dvd hg.ne' hv.ne').2 (Nat.gcd_dvd_right u v) p hp
  have hh : (u.gcd v).factorization p < m := by omega
  have hd : ∀ k ≤ m, p^k ∣ u.gcd v ↔ p^k ∣ x.gcd y := by
    intro k hk
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
    exact and_congr (congruent_pow_dvd_iff u x p k m hk huf) (congruent_pow_dvd_iff v y p k m hk hvf)
  have hlo := (hp.pow_dvd_iff_le_factorization hg.ne').2 (Nat.le_refl _)
  have hlo' := (hp.pow_dvd_iff_le_factorization hg'.ne').1 ((hd _ (by omega)).1 hlo)
  have hhi : ¬ p^((u.gcd v).factorization p+1) ∣ x.gcd y := by
    intro h
    have hz := (hp.pow_dvd_iff_le_factorization hg.ne').1 ((hd _ (by omega)).2 h)
    omega
  rw [hp.pow_dvd_iff_le_factorization hg'.ne'] at hhi
  omega

theorem shift_reduced_valuation_bounded (xs : List Nat) (s p E : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E)
    (hs : p^(xs.length*E+1) ∣ s) :
    (unitSum xs).den.factorization p =
      (unitSum (xs.map (·+s))).den.factorization p := by
  let ys := xs.map (·+s)
  have hpos' : ∀ d ∈ ys, 0 < d := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have := hpos u hu
    omega
  have hbound : (denom xs).factorization p < xs.length*E+1 := by
    have := denom_factorization_bound xs p E hpos hb
    omega
  have hmod := congruent_cleared xs s (p^(xs.length*E+1)) hs
  have hD := congruent_factorization_below (denom xs) (denom ys) p _ (denom_pos xs hpos)
    (denom_pos ys hpos') hp hbound hmod.1
  have hG := congruent_gcd_valuation (numer xs) (denom xs) (numer ys) (denom ys) p _
    hp (denom_pos xs hpos) (denom_pos ys hpos') hmod.2 hmod.1 hbound
  change (unitSum xs).den.factorization p = (unitSum ys).den.factorization p
  rw [reduced_factorization_formula xs p hpos, reduced_factorization_formula ys p hpos',hD,hG]

theorem lcm_factorization_bound (xs : List Nat) (p E : Nat)
    (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E) :
    (listLCM xs).factorization p ≤ E := by
  induction xs with
  | nil => simp [listLCM]
  | cons a xs ih =>
    have ha := hpos a (by simp)
    have ht : ∀ d ∈ xs, 0 < d := fun d h => hpos d (by simp [h])
    have htail := ih ht (fun d h => hb d (by simp [h]))
    have hhead := hb a (by simp)
    change (a.lcm (listLCM xs)).factorization p ≤ E
    rw [Nat.factorization_lcm ha.ne' (listLCM_pos xs ht).ne']
    change max (a.factorization p) ((listLCM xs).factorization p) ≤ E
    omega

theorem lcm_shift_factorization_bounded (xs : List Nat) (s p E : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E)
    (hs : p^(E+1) ∣ s) :
    (listLCM xs).factorization p = (listLCM (xs.map (·+s))).factorization p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := hpos a (by simp)
    have ht : ∀ d ∈ xs, 0 < d := fun d h => hpos d (by simp [h])
    have hpos' : ∀ d ∈ xs.map (·+s), 0 < d := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      have := ht u hu
      omega
    have htail := ih ht (fun d h => hb d (by simp [h]))
    have hhead := hb a (by simp)
    have hm : Nat.ModEq (p^(E+1)) a (a+s) :=
      Nat.ModEq.rfl.add hs.zero_modEq_nat
    have hf := congruent_factorization_below a (a+s) p _ ha (by omega) hp (by omega) hm
    change (a.lcm (listLCM xs)).factorization p =
      ((a+s).lcm (listLCM (xs.map (·+s)))).factorization p
    rw [Nat.factorization_lcm ha.ne' (listLCM_pos xs ht).ne',
      Nat.factorization_lcm (by omega : a+s≠0) (listLCM_pos _ hpos').ne']
    change max (a.factorization p) ((listLCM xs).factorization p) =
      max ((a+s).factorization p) ((listLCM (xs.map (·+s))).factorization p)
    rw [hf,htail]

theorem loss_valuation_formula (xs : List Nat) (p : Nat)
    (hpos : ∀ d ∈ xs, 0 < d) :
    (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM xs).factorization p - (unitSum xs).den.factorization p := by
  have hdiv := reduced_den_divides_common_multiple xs _ (listLCM_pos xs hpos) hpos
    (fun d hd => dvd_listLCM xs d hd)
  rw [Nat.factorization_div hdiv]
  rfl

theorem translate_loss_bounded (xs : List Nat) (s p E : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E)
    (hs : p^(xs.length*E+1) ∣ s)
    (hs' : p^(E+1) ∣ s) :
    (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den).factorization p := by
  have hpos' : ∀ d ∈ xs.map (·+s), 0 < d := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have := hpos u hu
    omega
  rw [loss_valuation_formula xs p hpos,loss_valuation_formula _ p hpos',
    lcm_shift_factorization_bounded xs s p E hp hpos hb hs',
    shift_reduced_valuation_bounded xs s p E hp hpos hb hs]

/-- Uniform local periodicity, using a conservative power of the prime:
    if the prime-power threshold p^E covers a block's span then a shift
    divisible by p^(length*E+1) preserves the cancellation exponent. -/
theorem translate_loss_local (xs : List Nat) (s p E a D : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hn : xs.Nodup) (hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+D)
    (hthreshold : D < p^(E+1))
    (hs : p^(xs.length*E+1) ∣ s)
    (hs' : p^(E+1) ∣ s) :
    (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den).factorization p := by
  by_cases hb : ∀ d ∈ xs, d.factorization p ≤ E
  · exact translate_loss_bounded xs s p E hp hpos hb hs hs'
  · push Not at hb
    obtain ⟨d,hd,hf⟩ := hb
    let ys := xs.map (·+s)
    have hpos' : ∀ d ∈ ys, 0 < d := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      have := hpos u hu
      omega
    have hn' : ys.Nodup := by
      apply List.Nodup.map _ hn
      intro x y h
      change x+s=y+s at h
      omega
    have hspan' : ∀ d ∈ ys, a+s ≤ d ∧ d ≤ a+s+D := by
      intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      have := hspan u hu
      omega
    have hdiv : p^(E+1) ∣ d :=
      (hp.pow_dvd_iff_le_factorization (hpos d hd).ne').2 (by omega)
    have hshift : p^(E+1) ∣ d+s := Nat.dvd_add hdiv hs'
    have hmem : d+s ∈ ys := List.mem_map.mpr ⟨d,hd,rfl⟩
    have hL : p^(E+1) ∣ listLCM xs := Nat.dvd_trans hdiv (dvd_listLCM xs d hd)
    have hL' : p^(E+1) ∣ listLCM ys := Nat.dvd_trans hshift (dvd_listLCM ys _ hmem)
    have hl := (hp.pow_dvd_iff_le_factorization (listLCM_pos xs hpos).ne').1 hL
    have hl' := (hp.pow_dvd_iff_le_factorization (listLCM_pos ys hpos').ne').1 hL'
    have hbig : D < p^(listLCM xs).factorization p :=
      hthreshold.trans_le (Nat.pow_le_pow_right hp.pos hl)
    have hbig' : D < p^(listLCM ys).factorization p :=
      hthreshold.trans_le (Nat.pow_le_pow_right hp.pos hl')
    have hx := large_top_prime_survives xs a D p hp hpos hn hspan hbig (by omega)
    have hy := large_top_prime_survives ys (a+s) D p hp hpos' hn' hspan' hbig' (by omega)
    change (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM ys / (unitSum ys).den).factorization p
    rw [loss_valuation_formula xs p hpos, loss_valuation_formula ys p hpos',hx,hy]
    simp

/-- Fixed-span periodicity: once the shift is divisible by a sufficiently
    high power of the span LCM, the entire cancellation factor repeats. -/
theorem translate_loss_period (xs : List Nat) (s a D : Nat)
    (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+D)
    (hs : (listLCM (List.range' 1 D))^(xs.length+1) ∣ s) :
    listLCM xs / (unitSum xs).den =
      listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den := by
  by_cases hnil : xs = []
  · subst xs; rfl
  let ys := xs.map (·+s)
  let B := listLCM (List.range' 1 D)
  have hpos' : ∀ d ∈ ys, 0 < d := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have := hpos u hu
    omega
  have hn' : ys.Nodup := by
    apply List.Nodup.map _ hn
    intro x y h
    change x+s=y+s at h
    omega
  have hspan' : ∀ d ∈ ys, a+s ≤ d ∧ d ≤ a+s+D := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have := hspan u hu
    omega
  have hB : 0 < B := listLCM_pos _ (by intro d hd; obtain ⟨i,hi,he⟩ := List.mem_range'.mp hd; omega)
  have hdiv := reduced_den_divides_common_multiple xs _ (listLCM_pos xs hpos) hpos
    (fun d hd => dvd_listLCM xs d hd)
  have hdiv' := reduced_den_divides_common_multiple ys _ (listLCM_pos ys hpos') hpos'
    (fun d hd => dvd_listLCM ys d hd)
  have hQ : 0 < listLCM xs/(unitSum xs).den :=
    Nat.div_pos (Nat.le_of_dvd (listLCM_pos xs hpos) hdiv) (unitSum xs).den_pos
  have hQ' : 0 < listLCM ys/(unitSum ys).den :=
    Nat.div_pos (Nat.le_of_dvd (listLCM_pos ys hpos') hdiv') (unitSum ys).den_pos
  apply Nat.dvd_antisymm
  · apply (Nat.factorization_prime_le_iff_dvd hQ.ne' hQ'.ne').1
    intro p hp
    let E := B.factorization p
    have ht : D < p^(E+1) := by
      by_contra hn
      have hpB : p^(E+1) ∣ B := by
        apply dvd_listLCM _
        apply List.mem_range'.2
        have hpp := Nat.pow_pos (n:=E+1) hp.pos
        exact ⟨p^(E+1)-1, by omega, by omega⟩
      have ht := (hp.pow_dvd_iff_le_factorization hB.ne').1 hpB
      change E+1 ≤ E at ht
      omega
    by_cases hE : E=0
    · have h0 := (Nat.factorization_prime_le_iff_dvd hQ.ne' hB.ne').2
        (block_cancellation_loss xs a D hpos hn hspan) p hp
      change _ ≤ E at h0
      omega
    · have hpow : p^E ∣ B := (hp.pow_dvd_iff_le_factorization hB.ne').2 (Nat.le_refl _)
      have hpow' : (p^E)^(xs.length+1) ∣ B^(xs.length+1) := pow_dvd_pow_of_dvd hpow _
      rw [← pow_mul] at hpow'
      have h1 : xs.length*E+1 ≤ E*(xs.length+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm E xs.length]; omega
      have h2 : E+1 ≤ E*(xs.length+1) := by
        by_cases hx : xs.length=0
        · exact (hnil (List.length_eq_zero_iff.mp hx)).elim
        · rw [Nat.mul_add, Nat.mul_one]
          have hm := Nat.mul_le_mul_left E (show 1 ≤ xs.length by omega)
          simp at hm
          omega
      have hshift := translate_loss_local xs s p E a D hp hpos hn hspan ht
        (Nat.dvd_trans (pow_dvd_pow p h1) (Nat.dvd_trans hpow' hs))
        (Nat.dvd_trans (pow_dvd_pow p h2) (Nat.dvd_trans hpow' hs))
      exact Nat.le_of_eq hshift
  · apply (Nat.factorization_prime_le_iff_dvd hQ'.ne' hQ.ne').1
    intro p hp
    let E := B.factorization p
    have ht : D < p^(E+1) := by
      by_contra hn
      have hpB : p^(E+1) ∣ B := by
        apply dvd_listLCM _
        apply List.mem_range'.2
        have hpp := Nat.pow_pos (n:=E+1) hp.pos
        exact ⟨p^(E+1)-1, by omega, by omega⟩
      have ht := (hp.pow_dvd_iff_le_factorization hB.ne').1 hpB
      change E+1 ≤ E at ht
      omega
    by_cases hE : E=0
    · have h0 := (Nat.factorization_prime_le_iff_dvd hQ'.ne' hB.ne').2
        (block_cancellation_loss ys (a+s) D hpos' hn' hspan') p hp
      change _ ≤ E at h0
      omega
    · have hpow : p^E ∣ B := (hp.pow_dvd_iff_le_factorization hB.ne').2 (Nat.le_refl _)
      have hpow' : (p^E)^(xs.length+1) ∣ B^(xs.length+1) := pow_dvd_pow_of_dvd hpow _
      rw [← pow_mul] at hpow'
      have h1 : xs.length*E+1 ≤ E*(xs.length+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm E xs.length]; omega
      have h2 : E+1 ≤ E*(xs.length+1) := by
        by_cases hx : xs.length=0
        · exact (hnil (List.length_eq_zero_iff.mp hx)).elim
        · rw [Nat.mul_add, Nat.mul_one]
          have hm := Nat.mul_le_mul_left E (show 1 ≤ xs.length by omega)
          simp at hm
          omega
      have hshift := translate_loss_local xs s p E a D hp hpos hn hspan ht
        (Nat.dvd_trans (pow_dvd_pow p h1) (Nat.dvd_trans hpow' hs))
        (Nat.dvd_trans (pow_dvd_pow p h2) (Nat.dvd_trans hpow' hs))
      exact Nat.le_of_eq hshift.symm

#print axioms translate_loss_period
#print axioms translate_loss_local
#print axioms translate_loss_bounded
#print axioms lcm_shift_factorization_bounded
#print axioms shift_reduced_valuation_bounded
#print axioms congruent_pow_dvd_iff
#print axioms congruent_factorization_below
#print axioms congruent_cleared
end Erdos287
