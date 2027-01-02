import CompactPengDecorationTotient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
namespace Erdos287.CompactPole
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def mellinExponential (t s : ℝ) : ℂ :=
  Complex.exp (-((1 + (s : ℂ) * Complex.I) * (t : ℂ)))

theorem mellinExponential_norm (t s : ℝ) :
    ‖mellinExponential t s‖ = Real.exp (-t) := by
  rw [mellinExponential, Complex.norm_exp]
  congr 1
  simp

theorem mellinExponential_add (t u s : ℝ) :
    mellinExponential (t + u) s = mellinExponential t s * mellinExponential u s := by
  unfold mellinExponential
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem moebius_prime_product {W : ℕ} (S : Finset (OutsidePrime W)) :
    ArithmeticFunction.moebius (∏ p ∈ S, (p : ℕ)) = ∏ p ∈ S, ArithmeticFunction.moebius (p : ℕ) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    have hcop : (p : ℕ).Coprime (∏ q ∈ S, (q : ℕ)) :=
      (p.property.1.coprime_iff_not_dvd).mpr (fun h ↦ hp ((prime_dvd_product_iff p S).mp h))
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.gcd_eq_one, ih]

theorem mellinExponential_log_product {W : ℕ} (S : Finset (OutsidePrime W)) (N s : ℝ) :
    mellinExponential (Real.log ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) / Real.log N) s =
      ∏ p ∈ S, mellinExponential (Real.log (p : ℕ) / Real.log N) s := by
  induction S using Finset.induction with
  | empty => simp [mellinExponential]
  | @insert p S hp ih =>
    have hprod : (∏ q ∈ S, (q : ℕ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ ↦ q.property.1.ne_zero)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr p.property.1.ne_zero) (Nat.cast_ne_zero.mpr hprod),
      add_div, mellinExponential_add, ih]

def oneDivisorFactor (N : ℝ) (d : ℕ) (s : ℝ) : ℂ :=
  (ArithmeticFunction.moebius d : ℂ) * mellinExponential (Real.log d / Real.log N) s

theorem oneDivisorFactor_prime_product {W : ℕ} (S : Finset (OutsidePrime W)) (N s : ℝ) :
    oneDivisorFactor N (∏ p ∈ S, (p : ℕ)) s = ∏ p ∈ S, oneDivisorFactor N p s := by
  unfold oneDivisorFactor
  rw [moebius_prime_product, mellinExponential_log_product, Finset.prod_mul_distrib]
  push_cast
  rfl

def stateNumerator {k : ℕ} (N : ℝ) (p : ℕ) : PrimeState k → (Fin k → ℝ) → (Fin k → ℝ) → ℂ
  | .absent, _, _ => 1
  | .left i, s, _ => oneDivisorFactor N p (s i)
  | .right i, _, s' => oneDivisorFactor N p (s' i)
  | .both i, s, s' => oneDivisorFactor N p (s i) * oneDivisorFactor N p (s' i)

def stateWeight {k : ℕ} (N : ℝ) (p : ℕ) (v : PrimeState k) (s s' : Fin k → ℝ) : ℂ :=
  match v with
  | .absent => 1
  | _ => stateNumerator N p v s s' / (p : ℂ)

def divisorMellinFactor {k:ℕ} (N:ℝ) (d:Fin k→ℕ) (s:Fin k→ℝ) : ℂ := ∏ i,oneDivisorFactor N (d i) (s i)

theorem divisorMellinFactor_assemble_product {k W : ℕ} (a : PrimeDecoration k W) (N : ℝ)
    (s s' : Fin k → ℝ) :
    divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 s' =
      ∏ p ∈ a.support, stateNumerator N p (a p) s s' := by
  have hd : divisorMellinFactor N (assemble a).1 s = ∏ p ∈ a.support,
      ∏ i, if a p = PrimeState.left i ∨ a p = PrimeState.both i then oneDivisorFactor N p (s i) else 1 := by
    change (∏ i, oneDivisorFactor N (∏ p ∈ leftPrimes a i, (p : ℕ)) (s i)) = _
    simp_rw [oneDivisorFactor_prime_product, leftPrimes, Finset.prod_filter]
    exact Finset.prod_comm
  have he : divisorMellinFactor N (assemble a).2 s' = ∏ p ∈ a.support,
      ∏ i, if a p = PrimeState.right i ∨ a p = PrimeState.both i then oneDivisorFactor N p (s' i) else 1 := by
    change (∏ i, oneDivisorFactor N (∏ p ∈ rightPrimes a i, (p : ℕ)) (s' i)) = _
    simp_rw [oneDivisorFactor_prime_product, rightPrimes, Finset.prod_filter]
    exact Finset.prod_comm
  rw [hd, he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  cases hs : a p <;> simp [stateNumerator, Finset.prod_ite_eq, eq_comm]

def coordinateTotientTerm (N : ℝ) (d e : ℕ) (s t : ℝ) : ℂ :=
  oneDivisorFactor N d s * oneDivisorFactor N e t / ((Nat.lcm d e).totient : ℂ)

theorem coordinateTotientTerm_norm_le {N : ℝ} (_hN : 1 < N) (d e : ℕ) (s t : ℝ) :
    ‖coordinateTotientTerm N d e s t‖ ≤ pairTotientMajorant (Real.log N)⁻¹ (d, e) := by
  by_cases hd : d = 0
  · subst d
    simpa [coordinateTotientTerm, oneDivisorFactor] using pairTotientMajorant_nonneg (Real.log N)⁻¹ (0, e)
  by_cases he : e = 0
  · subst e
    simpa [coordinateTotientTerm, oneDivisorFactor] using pairTotientMajorant_nonneg (Real.log N)⁻¹ (d, 0)
  have hdpos := Nat.pos_of_ne_zero hd
  have hepos := Nat.pos_of_ne_zero he
  have hnorm (n : ℕ) (hn : 0 < n) (u : ℝ) :
      ‖mellinExponential (Real.log n / Real.log N) u‖ = (n : ℝ) ^ (-(Real.log N)⁻¹) := by
    rw [mellinExponential_norm, Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  have hmu (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_intCast, Int.norm_eq_abs] using
      (show (|ArithmeticFunction.moebius n| : ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
  apply le_trans _ (pairTotientMajorant_bound hdpos hepos)
  rw [coordinateTotientTerm, oneDivisorFactor, oneDivisorFactor, norm_div, norm_mul, norm_mul, norm_mul,
    hnorm d hdpos, hnorm e hepos, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (hmu d))
    (mul_le_of_le_one_left (by positivity) (hmu e)) (by positivity) (by positivity)


def decorationProduct {ι M:Type*} [Zero M] (w:ι→M→ℂ) (a:ι→₀M):ℂ:=∏ i ∈ a.support,w i (a i)
def totientStateWeight {n : ℕ} (N : ℝ) (p : ℕ) (v : PrimeState n) (s t : Fin n → ℝ) : ℂ :=
  match v with
  | .absent => 1
  | _ => stateNumerator N p v s t / ((p : ℂ) - 1)

theorem totientStateWeight_assemble_product {n W : ℕ} (N : ℝ) (a : PrimeDecoration n W)
    (s t : Fin n → ℝ) :
    decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a =
      ∏ j, coordinateTotientTerm N ((assemble a).1 j) ((assemble a).2 j) (s j) (t j) := by
  have hstate : ∀ p ∈ a.support, totientStateWeight N p (a p) s t =
      stateNumerator N p (a p) s t / ((p : ℕ) - 1 : ℕ) := by
    intro p hp
    have hne : a p ≠ .absent := Finsupp.mem_support_iff.mp hp
    cases hv : a p <;> simp_all [totientStateWeight, Nat.cast_sub p.property.1.one_le]
  unfold decorationProduct coordinateTotientTerm
  rw [Finset.prod_congr rfl hstate, Finset.prod_div_distrib, Finset.prod_div_distrib,
    Finset.prod_mul_distrib]
  change _ = divisorMellinFactor N (assemble a).1 s * divisorMellinFactor N (assemble a).2 t /
    ∏ j, ((Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient : ℂ)
  rw [divisorMellinFactor_assemble_product]
  congr 1
  exact_mod_cast (assemble_totient_product a).symm

theorem totientStateWeight_products_norm_le {n W : ℕ} {N : ℝ} (hN : 1 < N)
    (a : PrimeDecoration n W) (s t : Fin n → ℝ) :
    ‖decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a‖ ≤
      tupleTotientMajorant n (Real.log N)⁻¹ (assemble a) := by
  rw [totientStateWeight_assemble_product, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ coordinateTotientTerm_norm_le hN _ _ _ _)

theorem totientStateWeight_products_summable {n W : ℕ} {N : ℝ} (hN : 1 < N) (s t : Fin n → ℝ) :
    Summable (fun a : PrimeDecoration n W ↦
      decorationProduct (fun (p : OutsidePrime W) v ↦ totientStateWeight N p v s t) a) := by
  apply Summable.of_norm
  exact ((tupleTotientMajorant_summable n (inv_pos.mpr (Real.log_pos hN))).comp_injective assemble_injective).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun a ↦ totientStateWeight_products_norm_le hN a s t)


#print axioms totientStateWeight_products_norm_le
#print axioms totientStateWeight_products_summable
end
end Erdos287.CompactPole
