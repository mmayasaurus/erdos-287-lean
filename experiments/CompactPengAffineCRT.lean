/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.PrimeGapsLib.
Authors: Axiom Math

Modified for Erdős 287: extracted the complete finite CRT declarations from
PrimeGapsTheory/Sieve/CRT.lean; explicit mathlib imports.
-/
import CompactPengCappedArithmeticExpansion
import Mathlib.RingTheory.Coprime.Lemmas

/-! Finite CRT from PrimeGapsLib, retaining all residues and moduli. -/

open Finset

namespace Erdos287.CompactPole

/-- For coprime `a, b` and any residues `r1, r2`, there is `x` with `x ≡ r1 [ZMOD a]` and
`x ≡ r2 [ZMOD b]`.
-/
theorem compact_crt2 (a b : ℤ) (hab : IsCoprime a b) (r1 r2 : ℤ) :
    ∃ x : ℤ, x ≡ r1 [ZMOD a] ∧ x ≡ r2 [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨r1 * (v * b) + r2 * (u * a), Int.modEq_iff_dvd.2 ⟨r1 * u - r2 * u, ?_⟩,
    Int.modEq_iff_dvd.2 ⟨r2 * v - r1 * v, ?_⟩⟩
  · linear_combination (-r1) * huv
  · linear_combination (-r2) * huv

/-- For coprime `a, b`, a congruence mod `a*b` is equivalent to the pair of congruences mod `a` and
mod `b`.
-/
theorem compact_crt2_equiv (a b : ℤ) (hab : IsCoprime a b) (x : ℤ) (p : ℤ) :
    (p ≡ x [ZMOD a] ∧ p ≡ x [ZMOD b]) ↔ p ≡ x [ZMOD a * b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hab.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩⟩

/-- For a family of pairwise-coprime moduli `M i` over `i ∈ s` and any residues `R i`, there is `x`
such that satisfying all the congruences `p ≡ R i [ZMOD M i]` is equivalent to the single
congruence `p ≡ x [ZMOD ∏ i ∈ s, M i]`.
-/
theorem compact_crt_equiv {ι : Type*} (s : Finset ι) (M R : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ x : ℤ, ∀ p, (∀ i ∈ s, p ≡ R i [ZMOD M i]) ↔ p ≡ x [ZMOD ∏ i ∈ s, M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun p ↦ by simp [Int.ModEq]⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj hij ↦
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcopP : IsCoprime (M a) (∏ i ∈ s, M i) := IsCoprime.prod_right fun i hi ↦
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    obtain ⟨y, hy1, hy2⟩ := compact_crt2 (M a) (∏ i ∈ s, M i) hcopP (R a) x
    refine ⟨y, fun p ↦ ?_⟩
    rw [Finset.prod_insert ha, ← compact_crt2_equiv (M a) (∏ i ∈ s, M i) hcopP y p]
    refine ⟨fun hp ↦ ⟨(hp a (mem_insert_self a s)).trans hy1.symm,
      ((hx p).mp fun i hi ↦ hp i (mem_insert_of_mem hi)).trans hy2.symm⟩, ?_⟩
    rintro ⟨hpa, hps⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hpa.trans hy1
    · exact (hx p).mpr (hps.trans hy2) i hi'




/-- A slope coprime to the modulus gives exactly one affine root class. -/
theorem compact_exists_affine_residue (a q : ℕ) (haq : a.Coprime q) :
    ∃ r : ℤ, ∀ n : ℤ, (q : ℤ) ∣ (a : ℤ) * n + 1 ↔ n ≡ r [ZMOD q] := by
  obtain ⟨u, v, huv⟩ := haq.isCoprime
  refine ⟨-u, fun n => ?_⟩
  rw [Int.modEq_iff_dvd, show -u - n = -(n + u) by ring, dvd_neg]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨u * z + v * n, ?_⟩
    linear_combination u * hz - n * huv
  · rintro ⟨z, hz⟩
    refine ⟨(a : ℤ) * z + v, ?_⟩
    linear_combination (a : ℤ) * hz - huv

/-- Pairwise coprimality of the base modulus and all coordinate moduli. -/
def CompactCoprimeModuli {k : ℕ} (W : ℕ) (q : Fin k → ℕ) : Prop :=
  Pairwise (Function.onFun Nat.Coprime (Fin.cons W q : Fin (k + 1) → ℕ))

/-- Complete affine CRT, including the base residue modulo `W`. -/
theorem compact_exists_affine_crt {k : ℕ} (a q : Fin k → ℕ) (W v : ℕ)
    (ha : ∀ i, (a i).Coprime (q i)) (hpc : CompactCoprimeModuli W q) :
    ∃ r : ℤ, ∀ n : ℤ,
      (n ≡ (v : ℤ) [ZMOD W] ∧ ∀ i, (q i : ℤ) ∣ (a i : ℤ) * n + 1) ↔
        n ≡ r [ZMOD (W * ∏ i, q i : ℕ)] := by
  classical
  choose c hc using fun i => compact_exists_affine_residue (a i) (q i) (ha i)
  let M : Fin (k + 1) → ℤ := fun j => ((Fin.cons W q : Fin (k + 1) → ℕ) j : ℕ)
  let R : Fin (k + 1) → ℤ := Fin.cons (v : ℤ) c
  obtain ⟨r, hr⟩ := compact_crt_equiv Finset.univ M R (fun i _ j _ hij =>
    Nat.isCoprime_iff_coprime.mpr (hpc hij))
  refine ⟨r, fun n => ?_⟩
  have hprod : (∏ j, M j) = (W * ∏ i, q i : ℕ) := by
    simp only [M, ← Nat.cast_prod, Fin.prod_cons, Nat.cast_mul]
  rw [← hprod, ← hr n]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨h0, hn⟩ j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact h0
    · exact (hc i n).mp (hn i)
  · intro h
    exact ⟨h 0, fun i => (hc i n).mpr (h i.succ)⟩


end Erdos287.CompactPole
namespace Erdos287.CompactPole
set_option maxHeartbeats 1000000

theorem compact_nat_affine_crt {k:ℕ} (a q:Fin k→ℕ) (W:ℕ)
    (hW:0<W) (hq:∀ i,0<q i) (ha:∀ i,(a i).Coprime (q i))
    (hpc:CompactCoprimeModuli W q) :
    ∃ r:ℕ,∀ n:ℕ,(W∣n ∧ ∀ j,q j∣a j*n+1)↔n≡r [MOD (W*∏ j,q j)] :=by
  obtain ⟨r,hr⟩:=compact_exists_affine_crt a q W 0 ha hpc
  let Q:=W*∏ j,q j
  have hQ:0<Q:=Nat.mul_pos hW (Finset.prod_pos (fun j _=>hq j))
  let r₀:ℕ:=(r%(Q:ℤ)).toNat
  have hr₀:(r₀:ℤ)≡r [ZMOD (Q:ℤ)]:=by
    change (((r%(Q:ℤ)).toNat:ℕ):ℤ)≡r [ZMOD (Q:ℤ)]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hQ.ne'))]
    exact Int.mod_modEq _ _
  refine ⟨r₀,fun n=>?_⟩
  have hcast:∀ j,(a j:ℤ)*(n:ℤ)+1=((a j*n+1:ℕ):ℤ):=by intro j;push_cast;rfl
  have hn:=hr (n:ℤ)
  simp only [hcast,Int.natCast_dvd_natCast,Nat.cast_zero] at hn
  constructor
  · intro h
    have hh:=Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr h.1)
    exact Int.natCast_modEq_iff.mp ((hn.mp ⟨by simpa using hh,h.2⟩).trans hr₀.symm)
  · intro h
    have hh:=hn.mpr ((Int.natCast_modEq_iff.mpr h).trans hr₀)
    exact ⟨Nat.modEq_zero_iff_dvd.mp (Int.natCast_modEq_iff.mp (by simpa using hh.1)),hh.2⟩
#print axioms compact_nat_affine_crt
end Erdos287.CompactPole
