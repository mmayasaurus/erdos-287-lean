module

public import Harmonic

@[expose] public section


namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem mem_block_cover_wide (B d : Nat) (hb : 0 < B)
    (hlo : 500*B < d) (hhi : d ≤ 1358*B) :
    d ∈ (List.range' 500 858).flatMap (block B) := by
  let j := (d-1)/B
  have hjlo : 500 ≤ j := (Nat.le_div_iff_mul_le hb).2 (by omega)
  have hjhi : j < 1358 := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range'.mpr ⟨j-500, by omega, by omega⟩, ?_⟩
  have hd := Nat.mod_add_div (d-1) B
  have hrem := Nat.mod_lt (d-1) hb
  have he : (d-1)%B + j*B = d-1 := by simpa [j,Nat.mul_comm] using hd
  exact List.mem_range'.mpr ⟨(d-1)%B,hrem,by omega⟩

/-- A unit sum with distinct denominators cannot lie entirely above N
    when its largest denominator is at most the conservative endpoint. -/
theorem harmonic_low_member_wide (N U : Nat) (xs : List Nat) (hn : xs.Nodup)
    (hB : 0 < N/500) (hu : U ≤ 1358*(N/500))
    (hmax : ∀ d ∈ xs, d ≤ U) (hpos : ∀ d ∈ xs, 0 < d)
    (he : numer xs = denom xs) : ∃ d ∈ xs, d ≤ N := by
  by_cases hex : ∃ d ∈ xs, d ≤ N
  · exact hex
  · exfalso
    let B := N/500
    let J := List.range' 500 858
    let D := denom xs
    have hD : 0 < D := denom_pos xs hpos
    have hj : ∀ j ∈ J, 0 < j := by
      intro j hj
      obtain ⟨k,hk,e⟩ := List.mem_range'.mp hj
      omega
    have hdvd : ∀ d ∈ xs, d ∣ denom xs := by
      clear he hex hmax hpos hn hD
      induction xs with
      | nil => simp
      | cons a ys ih =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | ht
        · exact Nat.dvd_mul_right _ _
        · exact Nat.dvd_mul_left_of_dvd (ih d ht) a
    have hsum := sum_div_eq_of_cleared D xs hpos hdvd he
    have hmem : ∀ d ∈ xs, d ∈ J.flatMap (block B) := by
      intro d hm
      have hlt : N < d := Nat.lt_of_not_ge (fun h => hex ⟨d,hm,h⟩)
      have hdiv : 500*B ≤ N := by simpa [B,Nat.mul_comm] using Nat.div_mul_le_self N 500
      exact mem_block_cover_wide B d hB (by omega) (Nat.le_trans (hmax d hm) hu)
    have hDom := weighted_domination (fun d => D/d) xs _ hn hmem
    have hJ := Nat.le_trans hDom (block_flat_budget D B J hB hj)
    rw [hsum] at hJ
    have hAgg := aggregate_block_budget D J hj
    have hfrac : (harmonicBudget J).1 < (harmonicBudget J).2 := by decide +kernel
    generalize heq : harmonicBudget J = ab at hAgg hfrac
    rcases ab with ⟨a,b⟩
    have hfinal := Nat.le_trans (Nat.mul_le_mul_left b hJ) hAgg.2
    rw [Nat.mul_comm b D] at hfinal
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hfrac hD)) hfinal

#print axioms harmonic_low_member_wide
end Erdos287
