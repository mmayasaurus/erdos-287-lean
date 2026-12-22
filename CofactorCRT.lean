module

public import CofactorSmallMod
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Erdos287

/-- Verify a sparse table of combined classes; no scan of [0,m*n). -/
theorem sparse_crt_merge (x m n : Nat) (L R S : List Nat)
    (hmn : m.Coprime n)
    (hL : x%m ∈ L) (hR : x%n ∈ R)
    (cert : ∀ a ∈ L, ∀ b ∈ R, ∃ z ∈ S,
      z < m*n ∧ z%m = a ∧ z%n = b) :
    x%(m*n) ∈ S := by
  obtain ⟨z,hz,hlt,ha,hb⟩ := cert (x%m) hL (x%n) hR
  have h1 : x ≡ z [MOD m] := ha.symm
  have h2 : x ≡ z [MOD n] := hb.symm
  have hh : x ≡ z [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨h1,h2⟩
  change x%(m*n) = z%(m*n) at hh
  rwa [hh, Nat.mod_eq_of_lt hlt]

theorem small_mod_necessary (cs ks : List Nat) (A q t m : Nat)
    (hks : ks ∈ choices cs) (hs : (ks.map (fun d => A/d)).sum = q*t) :
    (q*t)%m ∈ reachableResidues m (cs.map (fun d => A/d)) := by
  rw [← hs]
  exact reachable_of_sublist m ((choices_sublist hks).map (fun d => A/d))

theorem quotient_bound (cs ks : List Nat) (A q : Nat) (hq : 0 < q)
    (hp : ∀ d ∈ cs, 0 < A/d) (hm : ks ∈ choices cs) (hn : ks ≠ [])
    (hd : q ∣ (ks.map (fun d => A/d)).sum) :
    ∃ t, 0 < t ∧ t ≤ ((cs.map (fun d => A/d)).sum)/q ∧
      (ks.map (fun d => A/d)).sum = q*t := by
  have sub := choices_sublist hm
  have sum_le (l r : List Nat) (h : l.Sublist r) : l.sum ≤ r.sum := by
    induction h with
    | slnil => simp
    | cons a h ih => simp only [List.sum_cons]; omega
    | cons_cons a h ih => simp only [List.sum_cons]; omega
  have hb := sum_le _ _ (sub.map (fun d => A/d))
  have hs : 0 < (ks.map (fun d => A/d)).sum := by
    cases ks with
    | nil => contradiction
    | cons a as =>
      have ha := hp a (sub.subset (by simp))
      simpa only [List.map_cons,List.sum_cons] using Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
  obtain ⟨t,ht⟩ := hd
  refine ⟨t, ?_, (Nat.le_div_iff_mul_le hq).2 ?_,ht⟩
  · cases t <;> simp_all
  · rw [Nat.mul_comm,← ht]; exact hb

#print axioms sparse_crt_merge
#print axioms quotient_bound
def crtCs := List.range' 1 32
def crtA : Nat := 144403552893600
def crtQ : Nat := 151566301

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quotient_crt_rejects : ∀ ks ∈ choices crtCs,
    crtQ ∣ (ks.map (fun d => crtA/d)).sum → ks = [] := by
  intro ks hm hd
  by_cases hn : ks = []
  · exact hn
  exfalso
  obtain ⟨t,hp,hb,hs⟩ := quotient_bound crtCs ks crtA crtQ (by decide)
    (by decide +kernel) hm hn hd
  change t ≤ 3866698 at hb
  have r0 : t%31 ∈ [0, 18] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 31 hm hs
    have eq : (crtQ*t)%31 = (crtQ*(t%31))%31 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 31,
        (crtQ*v)%31 ∈ reachableResidues 31 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 18] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r1 : t%29 ∈ [0, 24] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 29 hm hs
    have eq : (crtQ*t)%29 = (crtQ*(t%29))%29 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 29,
        (crtQ*v)%29 ∈ reachableResidues 29 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 24] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r2 : t%23 ∈ [0, 18] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 23 hm hs
    have eq : (crtQ*t)%23 = (crtQ*(t%23))%23 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 23,
        (crtQ*v)%23 ∈ reachableResidues 23 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 18] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r3 : t%19 ∈ [0, 17] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 19 hm hs
    have eq : (crtQ*t)%19 = (crtQ*(t%19))%19 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 19,
        (crtQ*v)%19 ∈ reachableResidues 19 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 17] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r4 : t%17 ∈ [0, 16] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 17 hm hs
    have eq : (crtQ*t)%17 = (crtQ*(t%17))%17 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 17,
        (crtQ*v)%17 ∈ reachableResidues 17 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 16] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r5 : t%13 ∈ [0, 10, 11, 12] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 13 hm hs
    have eq : (crtQ*t)%13 = (crtQ*(t%13))%13 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 13,
        (crtQ*v)%13 ∈ reachableResidues 13 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 10, 11, 12] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r6 : t%11 ∈ [0, 1, 4, 8] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 11 hm hs
    have eq : (crtQ*t)%11 = (crtQ*(t%11))%11 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 11,
        (crtQ*v)%11 ∈ reachableResidues 11 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 1, 4, 8] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r7 : t%5 ∈ [0, 4] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 5 hm hs
    have eq : (crtQ*t)%5 = (crtQ*(t%5))%5 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 5,
        (crtQ*v)%5 ∈ reachableResidues 5 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 4] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r8 : t%3 ∈ [0, 2] := by
    have hr := small_mod_necessary crtCs ks crtA crtQ t 3 hm hs
    have eq : (crtQ*t)%3 = (crtQ*(t%3))%3 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 3,
        (crtQ*v)%3 ∈ reachableResidues 3 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 2] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have z1 := sparse_crt_merge t 31 29 [0, 18] [0, 24] [0, 111, 372, 638] (by decide +kernel) r0 r1 (by decide +kernel)
  have z2 := sparse_crt_merge t 899 23 [0, 111, 372, 638] [0, 18] [0, 1909, 3335, 6665, 8091, 10000, 11426, 19251] (by decide +kernel) z1 r2 (by decide +kernel)
  have z3 := sparse_crt_merge t 20677 19 [0, 1909, 3335, 6665, 8091, 10000, 11426, 19251] [0, 17] [0, 43263, 52780, 81282, 90799, 134062, 172081, 189428, 218196, 227447, 256215, 270710, 299478, 308729, 337497, 354844] (by decide +kernel) z2 r3 (by decide +kernel)
  have z4 := sparse_crt_merge t 392863 17 [0, 43263, 52780, 81282, 90799, 134062, 172081, 189428, 218196, 227447, 256215, 270710, 299478, 308729, 337497, 354844] [0, 16] [0, 134062, 564944, 692341, 975154, 1123223, 1406036, 1533433, 1964315, 2098377, 2182511, 2529259, 2613393, 2793304, 2939469, 3224186, 3370351, 3588547, 4019429, 4146826, 4199340, 4577708, 4630222, 4757619, 5188501, 5406697, 5552862, 5837579, 5983744, 6163655, 6247789, 6594537] (by decide +kernel) z3 r4 (by decide +kernel)
  have ht : t%6678671 = t := Nat.mod_eq_of_lt (by omega)
  rw [ht] at z4
  have last : ∀ u ∈ [0, 134062, 564944, 692341, 975154, 1123223, 1406036, 1533433, 1964315, 2098377, 2182511, 2529259, 2613393, 2793304, 2939469, 3224186, 3370351, 3588547, 4019429, 4146826, 4199340, 4577708, 4630222, 4757619, 5188501, 5406697, 5552862, 5837579, 5983744, 6163655, 6247789, 6594537], 0 < u → u ≤ 3866698 →
      u%13 ∈ [0, 10, 11, 12] → u%11 ∈ [0, 1, 4, 8] → u%5 ∈ [0, 4] →
      u%3 ∈ [0, 2] → False := by decide +kernel
  exact last t z4 hp hb r5 r6 r7 r8

#print axioms quotient_crt_rejects
end Erdos287
