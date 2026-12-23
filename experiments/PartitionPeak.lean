module
public import BlockRationalTransport
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace Erdos287
/-- If a prime power divides the LCM of a list, it must divide
one member. This prevents falsely summing multiple lower p-adic
levels to simulate a higher level. -/
theorem prime_power_dvd_listLCM (p e : ℕ) (L : List ℕ)
    (hp : p.Prime) (he : 0<e) (h : p^e∣listLCM L) :
    ∃ a∈L,p^e∣a := by
  induction L with
  | nil =>
    have hle : p^e≤1 := Nat.le_of_dvd (by decide) (by simpa [listLCM] using h)
    have hpow : 1<p^e := Nat.one_lt_pow (Nat.ne_of_gt he) hp.one_lt
    omega
  | cons a L ih =>
    change p^e∣a.lcm (listLCM L) at h
    by_cases ha0 : a=0
    · exact ⟨a,by simp,by rw [ha0]; exact dvd_zero _⟩
    by_cases hL0 : listLCM L=0
    · obtain ⟨b,hb,hd⟩ := ih (by rw [hL0]; exact dvd_zero _)
      exact ⟨b,by simp [hb],hd⟩
    have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hL0)).mp h
    rw [Nat.factorization_lcm ha0 hL0] at hv
    change e ≤ max (a.factorization p) ((listLCM L).factorization p) at hv
    have hh : p^e∣a ∨ p^e∣listLCM L := by
      rcases le_max_iff.mp hv with h1|h2
      · exact Or.inl ((hp.pow_dvd_iff_le_factorization ha0).mpr h1)
      · exact Or.inr ((hp.pow_dvd_iff_le_factorization hL0).mpr h2)
    rcases hh with ha|hL
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨b,hb,hd⟩ := ih hL
      exact ⟨b,by simp [hb],hd⟩

/-- A prime-power peak in a block's reduced denominator needs
another block at that same height, not merely repeated lower powers. -/
theorem partition_prime_power_recurrence (A B : List (List ℕ)) (xs : List ℕ)
    (p e : ℕ) (hp : p.Prime) (he : 0<e)
    (hd : p^e∣(unitSum xs).den)
    (h : unitSum (A++xs::B).flatten=1) :
    ∃ ys∈A++B,p^e∣(unitSum ys).den := by
  obtain ⟨z,hz,hdiv⟩ := prime_power_dvd_listLCM p e _ hp he
    (dvd_trans hd (partition_reduced_transport A B xs h))
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hz
  exact ⟨ys,hy,hdiv⟩

#print axioms partition_prime_power_recurrence
end Erdos287
