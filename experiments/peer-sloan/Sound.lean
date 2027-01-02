import Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

namespace Windows
open Finset

theorem proth (k m a r : ℕ) (h : passed k m a r = true) :
    Nat.Prime (number k m) := by
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk,hm⟩,hlt⟩,hlen⟩,hw⟩ := h
  cases m with
  | zero => omega
  | succ m =>
    let N := number k (m+1)
    have he : N = k * 2^(m+1) + 1 := rfl
    have hpow : 0 < k * 2^(m+1) := by positivity
    have hn : 1 < N := by omega
    by_contra hf
    let p := N.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdiv : p ∣ N := Nat.minFac_dvd N
    have hsmall : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hf
    have hodd : ¬2 ∣ N := by rw [he,pow_succ,← mul_assoc]; omega
    have h2 : 2 < p := lt_of_le_of_ne hp.two_le (fun e => hodd (e.symm ▸ hdiv))
    have hres := congrArg (fun z => z % N) hw
    change fast N (start N a r k) m % N = (N-1) % N at hres
    rw [fast_spec, start_spec _ _ _ _ hlen, ← Nat.pow_mod, ← pow_mul] at hres
    have em : Nat.ModEq N (a^(k*2^m)) (N-1) := hres
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    have ca : ((a : ZMod p)^(k*2^m)) = -1 := by
      have cc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (em.of_dvd hdiv)
      rw [Nat.cast_pow] at cc
      have eq : ((N-1 : ℕ) : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hn.le]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      exact cc.trans (eq_neg_of_add_eq_zero_left eq)
    have cb : (a : ZMod p)^(k*2^(m+1)) = 1 := by
      rw [pow_succ,← mul_assoc,pow_mul,ca]; norm_num
    have cn : (a : ZMod p) ≠ 0 := by
      intro e
      rw [e, zero_pow (by omega : k*2^(m+1) ≠ 0)] at cb
      exact zero_ne_one cb
    have ct : ¬orderOf (a : ZMod p) ∣ k*2^m := by
      intro e
      have zz := orderOf_dvd_iff_pow_eq_one.mp e
      rw [ca] at zz
      have bad : ((2 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_ofNat, show (2 : ZMod p) = 1+1 by norm_num]
        exact add_eq_zero_iff_eq_neg.mpr zz.symm
      exact (Nat.not_dvd_of_pos_of_lt (by decide) h2) ((ZMod.natCast_eq_zero_iff _ _).mp bad)
    have hd := dvd_trans (twice_dvd m k _ (orderOf_dvd_of_pow_eq_one cb) ct)
      (ZMod.orderOf_dvd_card_sub_one cn)
    have hl := Nat.le_of_dvd (show 0 < p-1 by omega) hd
    have lt := Nat.mul_lt_mul_of_pos_right (show k < p by omega) hp.pos
    rw [pow_two] at hsmall
    have hle := Nat.mul_le_mul_left k (show 2^(m+1) ≤ p-1 by omega)
    have hm2 := Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) hk
    omega

theorem verified {p : ℕ} (c : PrimeCert p) : Nat.Prime p := by
  cases c with
  | tiny p l h => exact tiny_prime p l h
  | large k m a l h => exact proth k m a l h

lemma harm (x b : ℕ) (hx : 1 ≤ x) (hxb : x ≤ b) :
    (∑ n ∈ Ioc x b, 1 / (n : ℝ)) ≤ Real.log b - Real.log x := by
  induction b, hxb using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hp : 0 < (b : ℝ)+1 := by positivity
    have hq := Real.log_le_sub_one_of_pos (div_pos hb hp)
    rw [Real.log_div hb.ne' hp.ne'] at hq
    have id : (b : ℝ)/(b+1) - 1 = - (1/(b+1 : ℝ)) := by field_simp; ring
    rw [id] at hq
    rw [show Ioc x (b+1) = insert (b+1) (Ioc x b) by
      ext i; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp),Nat.cast_add_one]
    linarith

theorem continuous {l r : ℕ} (c : Chain l r) : ∀ B, l ≤ B → B ≤ r →
    ∃ x, x+1 ≤ B ∧ (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1 ∧
      ∀ y, (y=x ∨ y=x+1) → Excluded B y := by
  induction c with
  | @row lo hi x p q K D pc qc dk dp h =>
    simp only [joins, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,xl⟩,xp⟩,px⟩,qx⟩,kp⟩,kq⟩,sp⟩,sq⟩ := h
    intro B hl hr
    refine ⟨x, xl.trans hl, ?_, ?_⟩
    · have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hb : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
      have ht : 10*(B:ℝ) ≤ 27*x := by exact_mod_cast (show 10*B ≤ 27*x by omega)
      apply lt_of_le_of_lt (harm x B hx (by omega))
      rw [← Real.log_div hb.ne' hx'.ne', Real.log_lt_iff_lt_exp (div_pos hb hx')]
      apply lt_of_le_of_lt _ Real.exp_one_gt_d9
      rw [div_le_iff₀ hx']
      linarith
    · rintro y (rfl | rfl)
      · exact impossible (verified pc) (Nat.dvd_of_mod_eq_zero px) dk dp (hr.trans_lt kp) sp
      · exact impossible (verified qc) (Nat.dvd_of_mod_eq_zero qx) dk dp (hr.trans_lt kq) sq
  | join m _ _ ih jh =>
    intro B hl hr
    by_cases h : B ≤ m
    · exact ih B hl h
    · exact jh B (by omega) hr

end Windows
