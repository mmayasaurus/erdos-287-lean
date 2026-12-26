import SmoothReservoirGap
import Mathlib.Data.Nat.ModEq
open scoped BigOperators
namespace Erdos287

/-- In any span of length at least pq, a pair of coprime moduli
    p,q>1 produces a consecutive pair divisible by p and q
    respectively, without prime-distribution assumptions. -/
theorem consecutive_crt_contact (a b p q:ℕ)
    (hp:0<p) (hq:0<q) (hc:p.Coprime q)
    (hspan:a+p*q≤b) :
    ∃ n, a≤n ∧ n<b ∧ p∣n ∧ q∣n+1 := by
  let t := Nat.chineseRemainder hc (0:ℕ) (q-1)
  let n := a+((t.val+p*q-a%(p*q))%(p*q))
  have hprod : 0<p*q := Nat.mul_pos hp hq
  have hnlo : a≤n := by dsimp [n]; omega
  have hnhi : n<b := by
    have hm := Nat.mod_lt (t.val+p*q-a%(p*q)) hprod
    dsimp [n]
    omega
  have hmod : n ≡ t.val [MOD p*q] := by
    have hm := Nat.mod_lt a hprod
    have ha : a%(p*q)≤t.val+p*q := by omega
    have h1 : n ≡ a+(t.val+p*q-a%(p*q)) [MOD p*q] :=
      Nat.ModEq.add_left a (Nat.mod_modEq _ _)
    have h2 : a+(t.val+p*q-a%(p*q)) ≡ t.val+p*q [MOD p*q] := by
      have h := Nat.ModEq.add_right (t.val+p*q-a%(p*q)) (Nat.mod_modEq a (p*q)).symm
      have he : a%(p*q)+(t.val+p*q-a%(p*q))=t.val+p*q := by omega
      rwa [he] at h
    have h3 : t.val+p*q ≡ t.val [MOD p*q] := by
      simp [Nat.ModEq]
    exact h1.trans (h2.trans h3)
  have hmp : n ≡ 0 [MOD p] := (Nat.ModEq.of_dvd (dvd_mul_right p q) hmod).trans t.prop.1
  have hmq : n ≡ q-1 [MOD q] := (Nat.ModEq.of_dvd (dvd_mul_left q p) hmod).trans t.prop.2
  refine ⟨n,hnlo,hnhi,Nat.modEq_zero_iff_dvd.mp hmp,?_⟩
  have h := Nat.ModEq.add_right 1 hmq
  rw [Nat.sub_add_cancel (by omega : 1≤q)] at h
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (by simp [Nat.ModEq]))

/-- A smooth-only support cannot be gap-safe across a span of length
    pq when both coprime moduli p,q are forbidden divisors. -/
theorem no_gap_safe_smooth_reservoir (S:Finset ℕ) (a b p q:ℕ)
    (hp:0<p) (hq:0<q) (hc:p.Coprime q) (hspan:a+p*q≤b)
    (hP:∀ n∈S,¬p∣n) (hQ:∀ n∈S,¬q∣n) :
    ¬gapSafe S a b := by
  intro hg
  obtain ⟨n,ha,hb,hdp,hdq⟩ := consecutive_crt_contact a b p q hp hq hc hspan
  exact gap_safe_forbidden_pair S a b n hg ha hb (fun h=>hP n h hdp)
    (fun h=>hQ (n+1) h hdq)

#print axioms consecutive_crt_contact
#print axioms no_gap_safe_smooth_reservoir
end Erdos287
