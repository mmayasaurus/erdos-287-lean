module
public import PeriodicCancellation
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Erdos287

theorem rational_den_sub_valuation_le (u v : Rat) (p : Nat) (hp : p.Prime) :
    (u-v).den.factorization p ≤ max (u.den.factorization p) (v.den.factorization p) := by
  have h := Rat.sub_den_dvd_lcm u v
  have hf := (Nat.factorization_prime_le_iff_dvd (u-v).den_nz
    (Nat.lcm_ne_zero u.den_nz v.den_nz)).2 h p hp
  rw [Nat.factorization_lcm u.den_nz v.den_nz] at hf
  exact hf

/-- Additive congruence of rationals: the difference has no denominator
    divisible by the prime. For p^2E-divisible shifts, each reciprocal
    changes by such a rational whenever its valuation is at most E. -/
theorem reciprocal_shift_difference_integral (d s p E : Nat)
    (hp : p.Prime) (hd : 0 < d) (hE : 0 < E)
    (hb : d.factorization p ≤ E) (hs : p^(2*E) ∣ s) :
    ((1/(d:Rat)) - (1/((d+s:Nat):Rat))).den.factorization p = 0 := by
  have hp0 : 0 < d+s := by omega
  have hmod : Nat.ModEq (p^(2*E)) d (d+s) :=
    Nat.ModEq.rfl.add hs.zero_modEq_nat
  have hv := congruent_factorization_below d (d+s) p _ hd hp0 hp (by omega) hmod
  let D := d*(d+s)
  have hD : 0 < D := Nat.mul_pos hd hp0
  have hDfact : D.factorization p = d.factorization p + (d+s).factorization p := by
    dsimp [D]
    rw [Nat.factorization_mul hd.ne' hp0.ne']
    rfl
  have hs' : ((1/(d:Rat)) - (1/((d+s:Nat):Rat))) = Rat.divInt (s:Int) (D:Int) := by
    have hdq : (d:Rat) ≠ 0 := by exact_mod_cast hd.ne'
    have hpq : ((d+s:Nat):Rat) ≠ 0 := by exact_mod_cast hp0.ne'
    rw [Rat.divInt_eq_div]
    dsimp [D]
    push_cast
    have hsumq : (d:Rat)+(s:Rat) ≠ 0 := by exact_mod_cast hp0.ne'
    field_simp [hdq, hsumq]; ring
  rw [hs',Rat.divInt_ofNat,← Rat.normalize_eq_mkRat hD.ne',Rat.normalize_eq]
  change (D/(s.gcd D)).factorization p = 0
  rw [Nat.factorization_div (Nat.gcd_dvd_right s D)]
  change D.factorization p - (s.gcd D).factorization p = 0
  have hh : p^(D.factorization p) ∣ s := Nat.dvd_trans
    (pow_dvd_pow _ (by omega)) hs
  have hh' := (hp.pow_dvd_iff_le_factorization hD.ne').2 (Nat.le_refl _)
  have hg := Nat.dvd_gcd hh hh'
  have hG := (hp.pow_dvd_iff_le_factorization (Nat.gcd_pos_of_pos_right s hD).ne').1 hg
  omega

theorem unitSum_shift_difference_integral (xs : List Nat) (s p E : Nat)
    (hp : p.Prime) (hE : 0 < E)
    (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E)
    (hs : p^(2*E) ∣ s) :
    ((unitSum xs)-(unitSum (xs.map (·+s)))).den.factorization p = 0 := by
  induction xs with
  | nil => simp [unitSum]
  | cons a xs ih =>
    have hh := reciprocal_shift_difference_integral a s p E hp (hpos a (by simp)) hE
      (hb a (by simp)) hs
    have ht := ih (fun d hd => hpos d (by simp [hd])) (fun d hd => hb d (by simp [hd]))
    let x := (1/(a:Rat))
    let y := (1/((a+s:Nat):Rat))
    let u := unitSum xs
    let v := unitSum (xs.map (·+s))
    change ((x+u)-(y+v)).den.factorization p = 0
    have he : x+u-(y+v) = (x-y)+(u-v) := by ring
    rw [he]
    have hdiv := Rat.add_den_dvd_lcm (x-y) (u-v)
    have hf := (Nat.factorization_prime_le_iff_dvd ((x-y)+(u-v)).den_nz
      (Nat.lcm_ne_zero (x-y).den_nz (u-v).den_nz)).2 hdiv p hp
    rw [Nat.factorization_lcm (x-y).den_nz (u-v).den_nz] at hf
    change ((x-y)+(u-v)).den.factorization p ≤ max ((x-y).den.factorization p) ((u-v).den.factorization p) at hf
    change (x-y).den.factorization p = 0 at hh
    change (u-v).den.factorization p = 0 at ht
    omega

/-- Rational numbers with integral-at-p difference have the same
    denominator valuation at p. -/
theorem rat_difference_integral_eq_den_valuation (u v : Rat) (p : Nat)
    (hp : p.Prime) (h : (u-v).den.factorization p=0) :
    u.den.factorization p = v.den.factorization p := by
  have h1 := rational_den_sub_valuation_le (u-v) u p hp
  have he : (u-v)-u = -v := by ring
  rw [he,Rat.neg_den,h] at h1
  have h2 := rational_den_sub_valuation_le (u-v) (-v) p hp
  have he' : (u-v)-(-v)=u := by ring
  rw [he',Rat.neg_den,h] at h2
  omega

theorem translate_loss_sharp_bounded (xs : List Nat) (s p E : Nat)
    (hp : p.Prime) (hE : 0 < E)
    (hpos : ∀ d ∈ xs, 0 < d)
    (hb : ∀ d ∈ xs, d.factorization p ≤ E)
    (hs : p^(2*E) ∣ s) :
    (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den).factorization p := by
  have hpos' : ∀ d ∈ xs.map (·+s), 0 < d := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have := hpos u hu
    omega
  have hs' : p^(E+1) ∣ s := Nat.dvd_trans (pow_dvd_pow _ (by omega)) hs
  have h := unitSum_shift_difference_integral xs s p E hp hE hpos hb hs
  have hval := rat_difference_integral_eq_den_valuation _ _ p hp h
  rw [loss_valuation_formula _ _ hpos, loss_valuation_formula _ _ hpos',
    lcm_shift_factorization_bounded xs s p E hp hpos hb hs',hval]

theorem translate_loss_sharp_local (xs : List Nat) (s p E a D : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hn : xs.Nodup) (hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+D)
    (hthreshold : D < p^(E+1))
    (hE : 0 < E) (hs : p^(2*E) ∣ s) :
    (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den).factorization p := by
  have hs' : p^(E+1) ∣ s := Nat.dvd_trans (pow_dvd_pow _ (by omega)) hs
  by_cases hb : ∀ d ∈ xs, d.factorization p ≤ E
  · exact translate_loss_sharp_bounded xs s p E hp hE hpos hb hs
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


theorem translate_loss_square_period (xs : List Nat) (s a D : Nat)
    (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hspan : ∀ d ∈ xs, a ≤ d ∧ d ≤ a+D)
    (hs : (listLCM (List.range' 1 D))^2 ∣ s) :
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
      have hpow' : (p^E)^2 ∣ B^2 := pow_dvd_pow_of_dvd hpow _
      rw [← pow_mul] at hpow'
      have hshift := translate_loss_sharp_local xs s p E a D hp hpos hn hspan ht (by omega)
        (by rw [Nat.mul_comm 2 E]; exact Nat.dvd_trans hpow' hs)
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
      have hpow' : (p^E)^2 ∣ B^2 := pow_dvd_pow_of_dvd hpow _
      rw [← pow_mul] at hpow'
      have hshift := translate_loss_sharp_local xs s p E a D hp hpos hn hspan ht (by omega)
        (by rw [Nat.mul_comm 2 E]; exact Nat.dvd_trans hpow' hs)
      exact Nat.le_of_eq hshift.symm


theorem translate_loss_sharp_actual_local (xs : List Nat) (s p E : Nat)
    (hp : p.Prime) (hpos : ∀ d ∈ xs, 0 < d)
    (hn : xs.Nodup)
    (hthreshold : ∀ d ∈ xs, ∀ e ∈ xs, d ≠ e → ¬ p^(E+1) ∣ max d e-min d e)
    (hE : 0 < E) (hs : p^(2*E) ∣ s) :
    (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den).factorization p := by
  have hs' : p^(E+1) ∣ s := Nat.dvd_trans (pow_dvd_pow _ (by omega)) hs
  by_cases hb : ∀ d ∈ xs, d.factorization p ≤ E
  · exact translate_loss_sharp_bounded xs s p E hp hE hpos hb hs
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
    have hdiv : p^(E+1) ∣ d :=
      (hp.pow_dvd_iff_le_factorization (hpos d hd).ne').2 (by omega)
    have hshift : p^(E+1) ∣ d+s := Nat.dvd_add hdiv hs'
    have hmem : d+s ∈ ys := List.mem_map.mpr ⟨d,hd,rfl⟩
    have hL : p^(E+1) ∣ listLCM xs := Nat.dvd_trans hdiv (dvd_listLCM xs d hd)
    have hL' : p^(E+1) ∣ listLCM ys := Nat.dvd_trans hshift (dvd_listLCM ys _ hmem)
    have hl := (hp.pow_dvd_iff_le_factorization (listLCM_pos xs hpos).ne').1 hL
    have hl' := (hp.pow_dvd_iff_le_factorization (listLCM_pos ys hpos').ne').1 hL'
    have hge : 0 < (listLCM xs).factorization p := by omega
    have hge' : 0 < (listLCM ys).factorization p := by omega
    have hx : (unitSum xs).den.factorization p = (listLCM xs).factorization p := by
      have hle := (Nat.factorization_prime_le_iff_dvd (unitSum xs).den_nz (listLCM_pos xs hpos).ne').2
        (reduced_den_divides_common_multiple xs _ (listLCM_pos xs hpos) hpos (fun d hd => dvd_listLCM xs d hd)) p hp
      by_contra h
      obtain ⟨u,hu,v,hv,hne,huq,hvq⟩ := cancellation_has_two_sites xs p hp hpos hn (by omega)
      have hpow : p^(E+1) ∣ p^(listLCM xs).factorization p := pow_dvd_pow p hl
      have hu' := Nat.dvd_trans hpow huq
      have hv' := Nat.dvd_trans hpow hvq
      apply hthreshold u hu v hv hne
      rcases Nat.le_total u v with h | h
      · rw [max_eq_right h,min_eq_left h]
        exact Nat.dvd_sub hv' hu'
      · rw [max_eq_left h,min_eq_right h]
        exact Nat.dvd_sub hu' hv'
    have hy : (unitSum ys).den.factorization p = (listLCM ys).factorization p := by
      have hle := (Nat.factorization_prime_le_iff_dvd (unitSum ys).den_nz (listLCM_pos ys hpos').ne').2
        (reduced_den_divides_common_multiple ys _ (listLCM_pos ys hpos') hpos' (fun d hd => dvd_listLCM ys d hd)) p hp
      by_contra h
      obtain ⟨u,hu,v,hv,hne,huq,hvq⟩ := cancellation_has_two_sites ys p hp hpos' hn' (by omega)
      obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
      obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
      have hne' : u₀ ≠ v₀ := by intro h; subst v₀; exact hne rfl
      have hpow : p^(E+1) ∣ p^(listLCM ys).factorization p := pow_dvd_pow p hl'
      have hu' := Nat.dvd_trans hpow huq
      have hv' := Nat.dvd_trans hpow hvq
      apply hthreshold u₀ hu₀ v₀ hv₀ hne'
      have hu'' : p^(E+1) ∣ u₀ := by exact (Nat.dvd_add_iff_left hs').mpr hu'
      have hv'' : p^(E+1) ∣ v₀ := by exact (Nat.dvd_add_iff_left hs').mpr hv'
      rcases Nat.le_total u₀ v₀ with h | h
      · rw [max_eq_right h,min_eq_left h]
        exact Nat.dvd_sub hv'' hu''
      · rw [max_eq_left h,min_eq_right h]
        exact Nat.dvd_sub hu'' hv''
    change (listLCM xs / (unitSum xs).den).factorization p =
      (listLCM ys / (unitSum ys).den).factorization p
    rw [loss_valuation_formula xs p hpos, loss_valuation_formula ys p hpos',hx,hy]
    simp



theorem translate_loss_actual_square_period (xs ds : List Nat) (s : Nat)
    (hpos : ∀ d ∈ xs, 0 < d) (hn : xs.Nodup)
    (hds : ∀ d ∈ ds, 0 < d)
    (hcover : ∀ d ∈ xs, ∀ e ∈ xs, d ≠ e → max d e-min d e ∈ ds)
    (hs : (listLCM ds)^2 ∣ s) :
    listLCM xs / (unitSum xs).den =
      listLCM (xs.map (·+s)) / (unitSum (xs.map (·+s))).den := by
  by_cases hnil : xs = []
  · subst xs; rfl
  let ys := xs.map (·+s)
  let B := listLCM ds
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
  have hcover' : ∀ d ∈ ys, ∀ e ∈ ys, d ≠ e → max d e-min d e ∈ ds := by
    intro d hd e he hne
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have hne' : u ≠ v := by intro h; subst v; exact hne rfl
    have h := hcover u hu v hv hne'
    rcases Nat.le_total u v with hh | hh
    · rw [max_eq_right hh,min_eq_left hh] at h
      rw [max_eq_right (by change u+s≤v+s;omega),min_eq_left (by change u+s≤v+s;omega)]
      change (v+s)-(u+s) ∈ ds
      rwa [Nat.add_sub_add_right]
    · rw [max_eq_left hh,min_eq_right hh] at h
      rw [max_eq_left (by change v+s≤u+s;omega),min_eq_right (by change v+s≤u+s;omega)]
      change (u+s)-(v+s) ∈ ds
      rwa [Nat.add_sub_add_right]
  have hB : 0 < B := listLCM_pos _ hds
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
    have ht : ∀ d ∈ xs, ∀ e ∈ xs, d ≠ e → ¬ p^(E+1) ∣ max d e-min d e := by
      intro d hd e he hne h
      have hpB : p^(E+1) ∣ B := Nat.dvd_trans h (dvd_listLCM ds _ (hcover d hd e he hne))
      have ht := (hp.pow_dvd_iff_le_factorization hB.ne').1 hpB
      change E+1 ≤ E at ht
      omega
    by_cases hE : E=0
    · have h0 := (Nat.factorization_prime_le_iff_dvd hQ.ne' hB.ne').2
        (block_cancellation_distance_budget xs ds hpos hn hcover) p hp
      change _ ≤ E at h0
      omega
    · have hpow : p^E ∣ B := (hp.pow_dvd_iff_le_factorization hB.ne').2 (Nat.le_refl _)
      have hpow' : (p^E)^2 ∣ B^2 := pow_dvd_pow_of_dvd hpow _
      rw [← pow_mul] at hpow'
      have hshift := translate_loss_sharp_actual_local xs s p E hp hpos hn ht (by omega)
        (by rw [Nat.mul_comm 2 E]; exact Nat.dvd_trans hpow' hs)
      exact Nat.le_of_eq hshift
  · apply (Nat.factorization_prime_le_iff_dvd hQ'.ne' hQ.ne').1
    intro p hp
    let E := B.factorization p
    have ht : ∀ d ∈ xs, ∀ e ∈ xs, d ≠ e → ¬ p^(E+1) ∣ max d e-min d e := by
      intro d hd e he hne h
      have hpB : p^(E+1) ∣ B := Nat.dvd_trans h (dvd_listLCM ds _ (hcover d hd e he hne))
      have ht := (hp.pow_dvd_iff_le_factorization hB.ne').1 hpB
      change E+1 ≤ E at ht
      omega
    by_cases hE : E=0
    · have h0 := (Nat.factorization_prime_le_iff_dvd hQ'.ne' hB.ne').2
        (block_cancellation_distance_budget ys ds hpos' hn' hcover') p hp
      change _ ≤ E at h0
      omega
    · have hpow : p^E ∣ B := (hp.pow_dvd_iff_le_factorization hB.ne').2 (Nat.le_refl _)
      have hpow' : (p^E)^2 ∣ B^2 := pow_dvd_pow_of_dvd hpow _
      rw [← pow_mul] at hpow'
      have hshift := translate_loss_sharp_actual_local xs s p E hp hpos hn ht (by omega)
        (by rw [Nat.mul_comm 2 E]; exact Nat.dvd_trans hpow' hs)
      exact Nat.le_of_eq hshift.symm



#print axioms translate_loss_actual_square_period
#print axioms translate_loss_sharp_actual_local
#print axioms translate_loss_square_period
#print axioms translate_loss_sharp_local
#print axioms translate_loss_sharp_bounded
#print axioms rat_difference_integral_eq_den_valuation
#print axioms unitSum_shift_difference_integral
#print axioms reciprocal_shift_difference_integral
end Erdos287
