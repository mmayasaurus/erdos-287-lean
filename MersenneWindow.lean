module

public import BridgeCore

@[expose] public section

namespace Erdos287

private theorem no_upper_half_unit (P : Nat) (xs : List Nat)
    (hP : 0 < P) (hn : xs.Nodup) (hlo : ∀ d ∈ xs, P < d)
    (hhi : ∀ d ∈ xs, d < 2*P) : numer xs ≠ denom xs := by
  intro he
  have hp : ∀ d ∈ xs, 0 < d := fun d h => by have := hlo d h; omega
  let D := denom xs
  have hD : 0 < D := denom_pos xs hp
  have hdiv : ∀ d ∈ xs, d ∣ denom xs := by
    clear he hp hD hn hlo hhi
    induction xs with
    | nil => simp
    | cons a ys ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (ih d hd) a
  have hm : ∀ d ∈ xs, d ∈ List.range' (P+1) (P-1) := by
    intro d h
    exact List.mem_range'.mpr ⟨d-(P+1),by have := hlo d h; have := hhi d h; omega,
      by have := hlo d h; omega⟩
  have hcount : xs.length ≤ P-1 := by
    simpa using nodup_length_le_of_mem _ _ hn hm
  have hsum := sum_div_eq_of_cleared D xs hp hdiv he
  have bound (ys : List Nat) (hys : ∀ d ∈ ys, P < d) :
      (ys.map (fun d => D/d)).sum ≤ ys.length * (D/(P+1)) := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      have ha : D/a ≤ D/(P+1) := Nat.div_le_div_left (hys a (by simp)) (by omega)
      have hh := Nat.add_le_add ha (ih (fun d hd => hys d (List.mem_cons_of_mem _ hd)))
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using hh
  have hf := bound xs hlo
  have hn' := Nat.mul_le_mul_right (D/(P+1)) hcount
  have ht := Nat.div_mul_le_self D (P+1)
  have hr : 0 < D/(P+1) := by
    by_cases h : D/(P+1)=0
    · rw [h,Nat.mul_zero,hsum] at hf
      exact False.elim ((Nat.not_le_of_gt hD) hf)
    · exact Nat.pos_of_ne_zero h
  have he' : (P+1)*(D/(P+1)) = (D/(P+1))*(P+1) := Nat.mul_comm _ _
  have hg := Nat.mul_lt_mul_of_pos_right (show P-1 < P+1 by omega) hr
  rw [he'] at hg
  rw [hsum] at hf
  omega

/-- If a Mersenne number is prime, the interval up to the next twice-power
has two adjacent forbidden denominators (except the endpoint cases). -/
theorem mersenne_interval (k p : Nat) (hk : 3 ≤ k) (hpk : p+1 = 2^k)
    (primeP : ∀ r, r ∣ p → 1 < r → r < p → False) :
    intervalExcluded p (2^(k+1)-1) := by
  intro xs M hx hm hmax hlo hhi
  obtain ⟨_,hpos',hg,he⟩ := hx
  let P := 2^k
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hpP : p+1 = P := hpk
  have hP8 : 8 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp : 3 < p := by omega
  have hHi : M < 2*P := by rw [Nat.pow_succ, Nat.mul_comm] at hhi; dsimp [P]; omega
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => Nat.zero_lt_of_lt (hpos' d hd)
  have hn := smallGaps_nodup _ hg
  have omitP := absent_of_bounded_multiples p 0 2 2 xs (by omega) primeP hn hpos he
    (by intro d hd; have := hmax d hd; simp only [Nat.zero_add,Nat.pow_one]; omega)
    (by decide) (by change 3 < p; exact hp)
  have op : p ∉ xs := by
    intro h
    exact omitP p h (by simp)
  let t := k-1
  have htk : t+1=k := by dsimp [t]; omega
  have omitTwo := absent_of_bounded_multiples 2 t 1 1 xs (by decide)
    (by intro r _ lo hi; omega) hn hpos he
    (by rw [htk]; intro d hd; have := hmax d hd; omega)
    (by decide) (by decide)
  have oP : P ∉ xs := fun h => omitTwo P h (by rw [htk]; exact Nat.dvd_refl P)
  have hlow : ∃ d ∈ xs, d ≤ P := by
    apply Classical.byContradiction
    intro h
    exact no_upper_half_unit P xs hP hn
      (fun d hd => Nat.lt_of_not_ge (fun hh => h ⟨d,hd,hh⟩))
      (fun d hd => Nat.lt_of_le_of_lt (hmax d hd) hHi) he
  obtain ⟨d,hd,hnd⟩ := hlow
  have hleft : d < p := by
    have he0 : d ≠ p := fun e => op (e ▸ hd)
    have he1 : d ≠ P := fun e => oP (e ▸ hd)
    omega
  have hright : p+1 < M := by
    have he0 : M ≠ p := fun e => op (e ▸ hm)
    have he1 : M ≠ P := fun e => oP (e ▸ hm)
    omega
  exact no_internal_two_omissions xs p hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ op
    (by simpa [hpP] using oP)

#print axioms mersenne_interval
end Erdos287
