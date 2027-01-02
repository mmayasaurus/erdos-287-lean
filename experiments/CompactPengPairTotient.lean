import CompactPengTotientSeries
import Mathlib.Tactic
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
def gcdCoordinates (x : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd x.1 x.2, x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2)

theorem gcdCoordinates_injective : Function.Injective gcdCoordinates := by
  intro x y hxy
  have hg := congrArg Prod.fst hxy
  have ha := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.1) hxy
  have hb := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.2) hxy
  dsimp [gcdCoordinates] at hg ha hb
  apply Prod.ext
  · calc
      x.1 = (x.1 / Nat.gcd x.1 x.2) * Nat.gcd x.1 x.2 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = (y.1 / Nat.gcd y.1 y.2) * Nat.gcd y.1 y.2 := by rw [ha, hg]
      _ = y.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · calc
      x.2 = (x.2 / Nat.gcd x.1 x.2) * Nat.gcd x.1 x.2 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      _ = (y.2 / Nat.gcd y.1 y.2) * Nat.gcd y.1 y.2 := by rw [hb, hg]
      _ = y.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

def pairTotientMajorant (ε : ℝ) (x : ℕ × ℕ) : ℝ :=
  totientSeries (2 * ε) (Nat.gcd x.1 x.2) *
    totientSeries ε (x.1 / Nat.gcd x.1 x.2) * totientSeries ε (x.2 / Nat.gcd x.1 x.2)

theorem pairTotientMajorant_nonneg (ε : ℝ) (x : ℕ × ℕ) : 0 ≤ pairTotientMajorant ε x := by
  unfold pairTotientMajorant
  exact mul_nonneg (mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _)) (totientSeries_nonneg _ _)

theorem pairTotientMajorant_summable {ε : ℝ} (hε : 0 < ε) : Summable (pairTotientMajorant ε) := by
  have ha := totientSeries_summable hε
  have hg := totientSeries_summable (show 0 < 2 * ε by positivity)
  have hab := ha.mul_of_nonneg ha (totientSeries_nonneg ε) (totientSeries_nonneg ε)
  have hall := hg.mul_of_nonneg hab (totientSeries_nonneg _) (fun _ ↦ mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _))
  unfold pairTotientMajorant
  simpa only [Function.comp_def, gcdCoordinates, mul_assoc] using
    hall.comp_injective gcdCoordinates_injective

theorem pairTotientMajorant_bound {ε : ℝ} {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    (d : ℝ) ^ (-ε) * (e : ℝ) ^ (-ε) / ((Nat.lcm d e).totient : ℝ) ≤ pairTotientMajorant ε (d, e) := by
  let g := Nat.gcd d e
  let a := d / g
  let b := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hda : a * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have heb : b * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have ha : 0 < a := by nlinarith
  have hb : 0 < b := by nlinarith
  have hl : Nat.lcm d e = g * a * b := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
      _ = g * (g * a * b) := by rw [← hda, ← heb]; ring
  have hφg : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg
  have hφa : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hφb : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hφ : (g.totient : ℝ) * a.totient * b.totient ≤ (Nat.lcm d e).totient := by
    exact_mod_cast (show g.totient * a.totient * b.totient ≤ (Nat.lcm d e).totient by
      rw [hl]
      exact (Nat.mul_le_mul_right _ (Nat.totient_super_multiplicative g a)).trans
        (Nat.totient_super_multiplicative (g * a) b))
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ (d : ℝ) ^ (-ε) * (e : ℝ) ^ (-ε) by positivity)
    (mul_pos (mul_pos hφg hφa) hφb) hφ
  apply hfrac.trans_eq
  change _ = totientSeries (2 * ε) g * totientSeries ε a * totientSeries ε b
  unfold totientSeries
  rw [← hda, ← heb]
  push_cast
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ a) (by positivity : (0 : ℝ) ≤ g),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ b) (by positivity : (0 : ℝ) ≤ g)]
  rw [show -(2 * ε) = -ε + -ε by ring, Real.rpow_add (by exact_mod_cast hg)]
  ring

theorem pairTotientMajorant_tsum_bound {v : ℝ} (hv : 0 < v) :
    (∑' x : ℕ × ℕ, pairTotientMajorant v⁻¹ x) ≤ (v + 2) ^ 6 := by
  let ε := v⁻¹
  have hε : 0 < ε := inv_pos.mpr hv
  have hf := totientSeries_summable hε
  have hg := totientSeries_summable (show 0 < 2 * ε by positivity)
  have hff := hf.mul_of_nonneg hf (totientSeries_nonneg _) (totientSeries_nonneg _)
  have hall := hg.mul_of_nonneg hff (totientSeries_nonneg _)
    (fun _ ↦ mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _))
  have ht := tsum_comp_le_tsum_of_inj hall (fun _ ↦ mul_nonneg (totientSeries_nonneg _ _)
    (mul_nonneg (totientSeries_nonneg _ _) (totientSeries_nonneg _ _))) gcdCoordinates_injective
  have hgs : (∑' n, totientSeries (2 * ε) n) ≤ (v + 2) ^ 2 := by
    apply (totientSeries_tsum_bound (show 0 < 2 * ε by positivity)).trans
    dsimp [ε]
    rw [mul_inv_rev, inv_inv]
    nlinarith [sq_nonneg v]
  have hfs : (∑' n, totientSeries ε n) ≤ (v + 2) ^ 2 := by simpa [ε, add_comm] using totientSeries_tsum_bound hε
  calc
    _ ≤ (∑' n, totientSeries (2 * ε) n) * ((∑' n, totientSeries ε n) * ∑' n, totientSeries ε n) := by
      rw [hf.tsum_mul_tsum hf hff, hg.tsum_mul_tsum hff hall]
      simpa only [Function.comp_def, gcdCoordinates, pairTotientMajorant, mul_assoc, ε] using ht
    _ ≤ (v + 2) ^ 2 * ((v + 2) ^ 2 * (v + 2) ^ 2) := by
      have hf0 : 0 ≤ ∑' n, totientSeries ε n := tsum_nonneg (totientSeries_nonneg _)
      exact mul_le_mul hgs (mul_le_mul hfs hfs hf0 (by positivity)) (mul_nonneg hf0 hf0) (by positivity)
    _ = _ := by ring


#print axioms pairTotientMajorant_bound
#print axioms pairTotientMajorant_tsum_bound
end
end Erdos287.CompactPole
