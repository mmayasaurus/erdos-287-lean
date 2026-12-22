module

public import FrontierArithmetic
public import ResidueExperiment

@[expose] public section


namespace Erdos287

def block (B j : Nat) := List.range' (j*B+1) B

theorem mem_block_cover (B d : Nat) (hb : 0 < B)
    (hlo : 64*B < d) (hhi : d ≤ 173*B) :
    d ∈ (List.range' 64 109).flatMap (block B) := by
  let j := (d-1)/B
  have hjlo : 64 ≤ j := (Nat.le_div_iff_mul_le hb).2 (by omega)
  have hjhi : j < 173 := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range'.mpr ⟨j-64, by omega, by omega⟩, ?_⟩
  have hd := Nat.mod_add_div (d-1) B
  have hrem := Nat.mod_lt (d-1) hb
  have he : (d-1)%B + j*B = d-1 := by simpa [j,Nat.mul_comm] using hd
  exact List.mem_range'.mpr ⟨(d-1)%B,hrem,by omega⟩

theorem block_flat_budget (D B : Nat) (js : List Nat) (hb : 0 < B)
    (hj : ∀ j ∈ js, 0 < j) :
    ((js.flatMap (block B)).map (fun d => D/d)).sum ≤
      (js.map (fun j => D/j)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have ht := ih (fun k hk => hj k (List.mem_cons_of_mem _ hk))
    have hd : ∀ d ∈ block B j, j*B ≤ d := by
      intro d hm
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hm
      omega
    have h := block_budget D j B (hj j (by simp)) hb (block B j)
      (by simp [block]) hd
    simp only [List.flatMap_cons,List.map_append,nat_sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add h ht

/-- A unit sum with distinct denominators cannot lie entirely above N
    when its largest denominator is at most the conservative endpoint. -/
theorem harmonic_low_member (N U : Nat) (xs : List Nat) (hn : xs.Nodup)
    (hB : 0 < N/64) (hu : U ≤ 173*(N/64))
    (hmax : ∀ d ∈ xs, d ≤ U) (hpos : ∀ d ∈ xs, 0 < d)
    (he : numer xs = denom xs) : ∃ d ∈ xs, d ≤ N := by
  by_cases hex : ∃ d ∈ xs, d ≤ N
  · exact hex
  · exfalso
    let B := N/64
    let J := List.range' 64 109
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
      have hdiv : 64*B ≤ N := by simpa [B,Nat.mul_comm] using Nat.div_mul_le_self N 64
      exact mem_block_cover B d hB (by omega) (Nat.le_trans (hmax d hm) hu)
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

#print axioms harmonic_low_member
end Erdos287
