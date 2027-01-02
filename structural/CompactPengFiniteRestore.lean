import CompactPengMarkedLocal
import Mathlib.Tactic
open Erdos287.BFMCoefficients Erdos287.ZeroMomentMellin Erdos287.EulerFactors Erdos287.SinglePrimeMoment
namespace Erdos287.CompactPole
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
theorem totientStateWeight_coordinate_sum {n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ)
    (s t : Fin n → ℝ) (j : Fin n) :
    totientStateWeight N p (.left j) s t + totientStateWeight N p (.right j) s t +
      totientStateWeight N p (.both j) s t =
      -((p : ℂ) ^ (-mellinShift N (s j)) + (p : ℂ) ^ (-mellinShift N (t j)) -
        (p : ℂ) ^ (-(mellinShift N (s j) + mellinShift N (t j)))) / ((p : ℂ) - 1) := by
  have hstate : totientStateWeight N p (.left j) s t + totientStateWeight N p (.right j) s t +
      totientStateWeight N p (.both j) s t =
      (p : ℂ) / ((p : ℂ) - 1) * coordinatePrimeContribution N p (s j) (t j) := by
    rw [← stateWeight_coordinate_sum hp N s t j]
    unfold totientStateWeight stateWeight
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp
  rw [hstate, coordinatePrimeContribution_eq hp]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

theorem totientStateWeight_sum {n : ℕ} {p : ℕ} (hp : p.Prime) (N : ℝ) (s t : Fin n → ℝ) :
    (∑ v : PrimeState n, totientStateWeight N p v s t) =
      primeLocalFactor p ((p : ℝ) - 1) (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) := by
  rw [← (primeStateEquiv n).symm.sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, primeStateEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  change 1 + (_ + (_ + _)) = _
  simp_rw [← Finset.sum_add_distrib]
  have hsum : (∑ j : Fin n, (totientStateWeight N p (.left j) s t +
      (totientStateWeight N p (.right j) s t + totientStateWeight N p (.both j) s t))) =
      ∑ j : Fin n, -((p : ℂ) ^ (-mellinShift N (s j)) + (p : ℂ) ^ (-mellinShift N (t j)) -
        (p : ℂ) ^ (-(mellinShift N (s j) + mellinShift N (t j)))) / ((p : ℂ) - 1) := by
    apply Finset.sum_congr rfl
    intro j _
    simpa only [add_assoc] using totientStateWeight_coordinate_sum hp N s t j
  rw [hsum]
  unfold primeLocalFactor localFactor primePower
  push_cast
  rw [Finset.mul_sum]
  simp only [neg_div, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem totientEuler_hasProd {n W : ℕ} {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    HasProd (fun p : OutsidePrime W ↦ primeLocalFactor p ((p : ℝ) - 1)
      (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)))
      (∑' a : PrimeDecoration n W, decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a) := by
  have hp := hasProd_state_sums (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t)
    (fun _ ↦ rfl) (totientStateWeight_products_summable hN s t)
  have hfun : (fun p : OutsidePrime W ↦ ∑ v : PrimeState n, totientStateWeight N p v s t) =
      fun p : OutsidePrime W ↦ primeLocalFactor p ((p : ℝ) - 1)
        (fun j ↦ mellinShift N (s j)) (fun j ↦ mellinShift N (t j)) :=
    funext fun p ↦ totientStateWeight_sum p.property.1 N s t
  rwa [hfun] at hp

def smallPrimeSet (W y : ℕ) : Finset ℕ := Nat.primesLE y \ W.primeFactors

theorem mem_smallPrimeSet {W y p : ℕ} (hW : 0 < W) :
    p ∈ smallPrimeSet W y ↔ p.Prime ∧ p ≤ y ∧ ¬p ∣ W := by
  classical
  simp only [smallPrimeSet, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpy, hp⟩, hn⟩
    exact ⟨hp, hpy, fun hd ↦ hn (Nat.mem_primeFactors.mpr ⟨hp, hd, hW.ne'⟩)⟩
  · rintro ⟨hp, hpy, hn⟩
    exact ⟨⟨hpy, hp⟩, fun h ↦ hn (Nat.dvd_of_mem_primeFactors h)⟩

def smallOutsidePrimes (W y : ℕ) : Finset (OutsidePrime W) := by
  classical
  exact (smallPrimeSet W y).subtype (fun p ↦ p.Prime ∧ ¬p ∣ W)

theorem mem_smallOutsidePrimes {W y : ℕ} (hW : 0 < W) (p : OutsidePrime W) :
    p ∈ smallOutsidePrimes W y ↔ (p : ℕ) ≤ y := by
  classical
  simp only [smallOutsidePrimes, Finset.mem_subtype, mem_smallPrimeSet hW, p.property.1, p.property.2,
    true_and, not_false_eq_true, and_true]

theorem prod_smallOutsidePrimes {W y : ℕ} (hW : 0 < W) (f : ℕ → ℂ) :
    (∏ p ∈ smallOutsidePrimes W y, f p) = ∏ p ∈ smallPrimeSet W y, f p := by
  classical
  exact Finset.prod_subtype_of_mem f (fun p hp ↦
    let h := (mem_smallPrimeSet hW).mp hp; ⟨h.1, h.2.2⟩)

theorem finiteFrozenProduct_smallPrimeSet (W y : ℕ) :
    finiteFrozenProduct (smallPrimeSet W y) = (preSievedPrimeProduct y W : ℂ) := by
  unfold finiteFrozenProduct smallPrimeSet preSievedPrimeProduct
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  push_cast
  rfl

theorem twoMarkedPrimeFactors_multipliable {k n W : ℕ}
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    Multipliable (fun p : OutsidePrime W ↦ twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) := by
  have hp := totientEuler_hasProd (W := W) hN (fun r ↦ s (e (.inr r))) (fun r ↦ t (e (.inr r)))
  exact (hp.congr_fun fun p ↦ twoMarkedPrimeFactor_eq_localFactor p.property.1 N e s t).multipliable

theorem tprod_finite_modification {ι : Type*} (f g : ι → ℂ) (hf : Multipliable f)
    (S : Finset ι) (hout : ∀ p ∉ S, g p = f p) (hzero : ∀ p ∈ S, f p ≠ 0) :
    (∏' p, g p) = ((∏ p ∈ S, g p) / ∏ p ∈ S, f p) * ∏' p, f p := by
  classical
  let r := fun p ↦ if p ∈ S then g p / f p else 1
  have hr : HasProd r (∏ p ∈ S, r p) := hasProd_prod_of_ne_finset_one (by
    intro p hp
    exact ite_eq_right hp)
  have heq (p : ι) : g p = r p * f p := by
    by_cases hp : p ∈ S
    · dsimp [r]
      rw [ite_eq_left hp, div_mul_cancel₀ _ (hzero p hp)]
    · dsimp [r]
      rw [ite_eq_right hp, one_mul, hout p hp]
  have hprod : (∏ p ∈ S, r p) = (∏ p ∈ S, g p) / ∏ p ∈ S, f p := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ ite_eq_left hp
  have hh := (hr.mul hf.hasProd).congr_fun heq
  rw [hprod] at hh
  exact hh.tprod_eq

theorem cappedEulerProduct_restore {k n W y : ℕ} (hW : 0 < W)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ)
    (hB : (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) ≠ 0) :
    (∏' p : OutsidePrime W, markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) =
    ((∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ smallPrimeSet W y, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) *
      ∏' p : OutsidePrime W, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t := by
  classical
  have hrestore := tprod_finite_modification
    (fun p : OutsidePrime W ↦ twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)
    (fun p : OutsidePrime W ↦ markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t)
    (twoMarkedPrimeFactors_multipliable e hN s t) (smallOutsidePrimes W y)
    (fun p hp ↦ ite_eq_right (fun hy ↦ hp ((mem_smallOutsidePrimes hW p).mpr hy)))
    (fun p hp ↦ Finset.prod_ne_zero_iff.mp hB p.val ((mem_smallPrimeSet hW).mpr
      ⟨p.property.1, (mem_smallOutsidePrimes hW p).mp hp, p.property.2⟩))
  have hfinite : (∏ p ∈ smallOutsidePrimes W y, markedCappedPrimeFactor N y (e (.inl 0)) (e (.inl 1)) p s t) =
      ∏ p ∈ smallPrimeSet W y, markedPrimeFactor N (e (.inl 0)) p s t := by
    rw [← prod_smallOutsidePrimes hW]
    apply Finset.prod_congr rfl
    intro p hp
    exact ite_eq_left ((mem_smallOutsidePrimes hW p).mp hp)
  rw [hfinite, prod_smallOutsidePrimes (y := y) hW
    (fun p ↦ twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)] at hrestore
  exact hrestore
theorem retained_dimension_le {k m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin k) : n ≤ k := by
  have he := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at he
  omega

def compactOneMarkedEquiv {k : ℕ} (i : Fin k) : (Fin 1 ⊕ Fin (k - 1)) ≃ Fin k := by
  let hdim : 1 + (k - 1) = k := by have hi := i.isLt; omega
  let e := finSumFinEquiv.trans (finCongr hdim)
  exact e.trans (Equiv.swap (e (.inl 0)) i)

@[simp] theorem compactOneMarkedEquiv_marked {k : ℕ} (i : Fin k) :
    compactOneMarkedEquiv i (.inl 0) = i := by
  simp [compactOneMarkedEquiv]

theorem compactOneMarkedEquiv_retained_ne {k : ℕ} (i : Fin k) (j : Fin (k - 1)) :
    compactOneMarkedEquiv i (.inr j) ≠ i := by
  rw [← compactOneMarkedEquiv_marked i]
  intro h
  have hc := (compactOneMarkedEquiv i).injective h
  cases hc

private theorem two_le_of_ne {k : ℕ} (i j : Fin k) (hij : i ≠ j) : 2 ≤ k := by
  by_contra h
  have hval : i.val = j.val := by have hi := i.isLt; have hj := j.isLt; omega
  exact hij (Fin.ext hval)


theorem near_one_ne_zero {z : ℂ} {a : ℝ} (hz : ‖z - 1‖ ≤ a) (ha : a < 1) : z ≠ 0 := by
  intro h
  simp only [h, zero_sub, norm_neg, norm_one] at hz
  linarith

theorem near_one_quotient_error {z w : ℂ} {a : ℝ}
    (hz : ‖z - 1‖ ≤ a) (hw : ‖w - 1‖ ≤ a) (ha : a ≤ 1 / 4) :
    ‖z / w - 1‖ ≤ 4 * a := by
  have ha0 := (norm_nonneg _).trans hz
  have hw0 := near_one_ne_zero hw (by linarith)
  have hl := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one, norm_sub_rev] at hl
  have hlow : 1 / 2 ≤ ‖w‖ := by linarith
  have hnum : ‖z - w‖ ≤ 2 * a := by
    have heq : z - w = (z - 1) - (w - 1) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [show z / w - 1 = (z - w) / w by field_simp, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hw0)).mpr
  nlinarith

theorem near_one_product_error {z w : ℂ} {a b : ℝ}
    (hz : ‖z - 1‖ ≤ a) (hw : ‖w - 1‖ ≤ b) (hb : b ≤ 1) :
    ‖z * w - 1‖ ≤ 2 * a + b := by
  have ha0 := (norm_nonneg _).trans hz
  have hnorm : ‖w‖ ≤ 2 := by
    have ht := norm_sub_norm_le w (1 : ℂ)
    rw [norm_one] at ht
    linarith
  rw [show z * w - 1 = (z - 1) * w + (w - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have ht := mul_le_mul hz hnorm (norm_nonneg _) ha0
  linarith

theorem restore_quotient_bound {A B M K Q P : ℂ} {a b : ℝ}
    (hM : M ≠ 0) (hK : K ≠ 0) (hP : P ≠ 0) (hMK : M = K * Q)
    (hA : ‖A / M - 1‖ ≤ a) (hB : ‖B / K - 1‖ ≤ a) (ha : a ≤ 1 / 4)
    (hQ : ‖Q / P - 1‖ ≤ b) (hb : b ≤ 1) :
    B ≠ 0 ∧ ‖(A / B) / P - 1‖ ≤ 8 * a + b := by
  have hY := near_one_ne_zero hB (by linarith)
  have hB0 : B ≠ 0 := (div_ne_zero_iff.mp hY).1
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hMK; exact hM hMK
  constructor
  · exact hB0
  have hratio : (A / B) / Q = (A / M) / (B / K) := by
    rw [hMK]
    field_simp
  have hquot : ‖(A / B) / Q - 1‖ ≤ 4 * a := by
    rw [hratio]
    exact near_one_quotient_error hA hB ha
  have heq : (A / B) / P = ((A / B) / Q) * (Q / P) := by field_simp
  rw [heq]
  exact (near_one_product_error hquot hQ hb).trans_eq (by ring)

theorem markedFinite_correction_error {k n U : ℕ} (e : (Fin 1 ⊕ Fin n) ≃ Fin k)
    (hn : 1 ≤ n) (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime) (hPlarge : ∀ p ∈ P, U < p)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    ‖(∏ p ∈ P, markedPrimeFactor N (e (.inl 0)) p s t) /
      (∏ p ∈ P, markedPrimeModel N (e (.inl 0)) p s t) - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  have hnk := retained_dimension_le e
  have hu : 100 * n ^ 2 ≤ U := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk 2)).trans hU
  have ht := large_factor_product_relative_error hn hu P hPlarge (fun p ↦ (p : ℝ) - 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith)
    (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r))))
    (fun _ ↦ (EulerFactors.mellinShift_re_pos hN _).le) (fun _ ↦ (EulerFactors.mellinShift_re_pos hN _).le)
  have hprod : (∏ p ∈ P, markedPrimeFactor N (e (.inl 0)) p s t) =
      ∏ p ∈ P, primeLocalFactor p ((p : ℝ) - 1) (fun r ↦ mellinShift N (s (e (.inr r))))
        (fun r ↦ mellinShift N (t (e (.inr r)))) :=
    Finset.prod_congr rfl fun p hp ↦ markedPrimeFactor_eq_localFactor (hPprime p hp) N e s t
  simp_rw [hprod, markedPrimeModel_eq e]
  apply ht.trans
  gcongr

theorem twoMarkedFinite_correction_error {k n U : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (hn : 1 ≤ n) (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ)
    (hPprime : ∀ p ∈ P, p.Prime) (hPlarge : ∀ p ∈ P, U < p)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ) :
    ‖(∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) /
      (∏ p ∈ P, twoMarkedPrimeModel N (e (.inl 0)) (e (.inl 1)) p s t) - 1‖ ≤ 100 * (k : ℝ) ^ 2 / U := by
  have hnk := retained_dimension_le e
  have hu : 100 * n ^ 2 ≤ U := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk 2)).trans hU
  have ht := large_factor_product_relative_error hn hu P hPlarge (fun p ↦ (p : ℝ) - 1)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by linarith)
    (fun r ↦ mellinShift N (s (e (.inr r)))) (fun r ↦ mellinShift N (t (e (.inr r))))
    (fun _ ↦ (EulerFactors.mellinShift_re_pos hN _).le) (fun _ ↦ (EulerFactors.mellinShift_re_pos hN _).le)
  have hprod : (∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) =
      ∏ p ∈ P, primeLocalFactor p ((p : ℝ) - 1) (fun r ↦ mellinShift N (s (e (.inr r))))
        (fun r ↦ mellinShift N (t (e (.inr r)))) :=
    Finset.prod_congr rfl fun p hp ↦ twoMarkedPrimeFactor_eq_localFactor (hPprime p hp) N e s t
  simp_rw [hprod, twoMarkedPrimeModel_eq e]
  apply ht.trans
  gcongr

theorem finiteRestore_relative_error {k n U y : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin k)
    (hn : 1 ≤ n) (hU : 100 * k ^ 2 ≤ U) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE y)
    (hPlarge : ∀ p ∈ P, U < p) (hy : 6 ≤ Real.log y)
    {N : ℝ} (hN : 1 < N) (s t : Fin k → ℝ)
    (ha : 100 * (k : ℝ) ^ 2 / U ≤ 1 / 4)
    (hsmall : 16 * (‖mellinShift N (s (e (.inl 1)))‖ + ‖mellinShift N (t (e (.inl 1)))‖) * Real.log y ≤ 1) :
    (∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t) ≠ 0 ∧
    ‖((∏ p ∈ P, markedPrimeFactor N (e (.inl 0)) p s t) /
        (∏ p ∈ P, twoMarkedPrimeFactor N (e (.inl 0)) (e (.inl 1)) p s t)) /
        finiteFrozenProduct P - 1‖ ≤
      800 * (k : ℝ) ^ 2 / U +
        16 * (‖mellinShift N (s (e (.inl 1)))‖ + ‖mellinShift N (t (e (.inl 1)))‖) * Real.log y := by
  classical
  let i := e (.inl 0)
  let j := e (.inl 1)
  have hpprime : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hP hp)
  have hij : i ≠ j := by
    intro h
    have hh := e.injective h
    have h01 := Sum.inl.inj hh
    have hv := congrArg Fin.val h01
    norm_num at hv
  have hk : 2 ≤ k := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at he
    omega
  have he1 : compactOneMarkedEquiv i (.inl 0) = i := compactOneMarkedEquiv_marked i
  have hA := markedFinite_correction_error (compactOneMarkedEquiv i) (by omega) hU P hpprime hPlarge hN s t
  rw [he1] at hA
  have hB := twoMarkedFinite_correction_error e hn hU P hpprime hPlarge hN s t
  have hM : (∏ p ∈ P, markedPrimeModel N i p s t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ markedPrimeModel_ne_zero (hpprime p hp) hN i s t
  have hK : (∏ p ∈ P, twoMarkedPrimeModel N i j p s t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ twoMarkedPrimeModel_ne_zero (hpprime p hp) hN i j s t
  have hMK : (∏ p ∈ P, markedPrimeModel N i p s t) =
      (∏ p ∈ P, twoMarkedPrimeModel N i j p s t) *
        finiteCoordinateModel P (mellinShift N (s j)) (mellinShift N (t j)) := by
    simp_rw [markedPrimeModel_restore N i j hij]
    rw [Finset.prod_mul_distrib]
    rfl
  have hz := (EulerFactors.mellinShift_re_pos hN (s j)).le
  have hw := (EulerFactors.mellinShift_re_pos hN (t j)).le
  have hL : 0 ≤ (‖mellinShift N (s j)‖ + ‖mellinShift N (t j)‖) * Real.log y :=
    mul_nonneg (by positivity) (by linarith)
  have hQ := finiteCoordinateModel_freeze hP hy hz hw (by dsimp [j] at *; nlinarith)
  have ht := restore_quotient_bound hM hK (finiteFrozenProduct_ne_zero hpprime) hMK hA hB ha hQ hsmall
  refine ⟨ht.1, ht.2.trans_eq ?_⟩
  dsimp [j]
  ring

#print axioms finiteRestore_relative_error
end
end Erdos287.CompactPole
