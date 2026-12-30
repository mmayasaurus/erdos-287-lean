import CompactWideRecurrence
import Mathlib.Data.Fintype.Pigeonhole
namespace CompactWideRecurrence

/-- The simultaneous recurrence also makes each exponent difference
a multiple of any prescribed positive period. -/
theorem recurrence_indices_period {ι : Type*} [Finite ι] (p : ι → ℕ)
    (hp : ∀ i, 1 < p i) (L : ℕ) (hP : ∀ i, p i ≤ L)
    (R : ℕ) (hR:0<R) (K : ℕ) :
    ∃ n m : ℕ, n+K < m ∧ (∀ i, normalizedBin (p i) n = normalizedBin (p i) m) ∧
      ∀ i, R∣(Nat.log (p i) (2^m)-Nat.log (p i) (2^n)) := by
  let f : ℕ → (ι → Fin (100*L) × Fin R) := fun n i =>
    (⟨normalizedBin (p i) n, lt_of_lt_of_le (bin_bounds (n:=n) (hp i)).2 (by have := hP i; omega)⟩,
      ⟨Nat.log (p i) (2^n)%R,Nat.mod_lt _ hR⟩)
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hy' : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨n, hn, _⟩ := hy'.exists_gt 0
  obtain ⟨m, hm, hnm⟩ := hy'.exists_gt (n+K)
  have hfn : f n = y := hn
  have hfm : f m = y := hm
  refine ⟨n,m,hnm,?_,?_⟩
  · intro i
    exact congrArg (fun g : ι → Fin (100*L) × Fin R => (g i).1.val) (hfn.trans hfm.symm)
  · intro i
    have eq:=congrArg (fun g : ι → Fin (100*L) × Fin R => (g i).2.val) (hfn.trans hfm.symm)
    change Nat.log (p i) (2^n)%R=Nat.log (p i) (2^m)%R at eq
    have hle:Nat.log (p i) (2^n)≤Nat.log (p i) (2^m):=Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨Nat.log (p i) (2^m)/R - Nat.log (p i) (2^n)/R, by have ha:=Nat.mod_add_div (Nat.log (p i) (2^n)) R; have hb:=Nat.mod_add_div (Nat.log (p i) (2^m)) R; have hc:=Nat.div_le_div_right (c:=R) hle; rw [Nat.mul_sub]; omega⟩

#print axioms recurrence_indices_period
end CompactWideRecurrence
