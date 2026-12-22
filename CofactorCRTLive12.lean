module

public import CofactorCRT

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem live12_crt_rejects : ∀ ks ∈ choices crtCs,
    172498247 ∣ (ks.map (fun d => crtA/d)).sum → ks = [] := by
  intro ks hm hd
  by_cases hn : ks = []
  · exact hn
  exfalso
  obtain ⟨t,hp,hb,hs⟩ := quotient_bound crtCs ks crtA 172498247 (by decide)
    (by decide +kernel) hm hn hd
  change t ≤ 3397490 at hb
  have r0 : t%31 ∈ [0, 16] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 31 hm hs
    have eq : (172498247*t)%31 = (172498247*(t%31))%31 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 31,
        (172498247*v)%31 ∈ reachableResidues 31 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 16] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r1 : t%29 ∈ [0, 10] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 29 hm hs
    have eq : (172498247*t)%29 = (172498247*(t%29))%29 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 29,
        (172498247*v)%29 ∈ reachableResidues 29 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 10] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r2 : t%23 ∈ [0, 4] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 23 hm hs
    have eq : (172498247*t)%23 = (172498247*(t%23))%23 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 23,
        (172498247*v)%23 ∈ reachableResidues 23 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 4] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r3 : t%19 ∈ [0, 5] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 19 hm hs
    have eq : (172498247*t)%19 = (172498247*(t%19))%19 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 19,
        (172498247*v)%19 ∈ reachableResidues 19 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 5] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r4 : t%17 ∈ [0, 6] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 17 hm hs
    have eq : (172498247*t)%17 = (172498247*(t%17))%17 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 17,
        (172498247*v)%17 ∈ reachableResidues 17 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 6] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r5 : t%13 ∈ [0, 3, 6, 9] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 13 hm hs
    have eq : (172498247*t)%13 = (172498247*(t%13))%13 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 13,
        (172498247*v)%13 ∈ reachableResidues 13 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 3, 6, 9] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r6 : t%11 ∈ [0, 2, 5, 8] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 11 hm hs
    have eq : (172498247*t)%11 = (172498247*(t%11))%11 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 11,
        (172498247*v)%11 ∈ reachableResidues 11 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 2, 5, 8] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have r7 : t%5 ∈ [0, 2] := by
    have hr := small_mod_necessary crtCs ks crtA 172498247 t 5 hm hs
    have eq : (172498247*t)%5 = (172498247*(t%5))%5 := (Nat.mul_mod_mod _ _ _).symm
    rw [eq] at hr
    have cert : ∀ v ∈ List.range 5,
        (172498247*v)%5 ∈ reachableResidues 5 (crtCs.map (fun d => crtA/d)) → v ∈ [0, 2] := by
      decide +kernel
    exact cert _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  have z1 := sparse_crt_merge t 31 29 [0, 16] [0, 10] [0, 155, 667, 822] (by decide +kernel) r0 r1 (by decide +kernel)
  have z2 := sparse_crt_merge t 899 23 [0, 155, 667, 822] [0, 4] [0, 667, 1798, 2465, 2852, 3519, 4650, 5317] (by decide +kernel) z1 r2 (by decide +kernel)
  have z3 := sparse_crt_merge t 20677 19 [0, 667, 1798, 2465, 2852, 3519, 4650, 5317] [0, 5] [0, 20677, 23142, 25327, 43819, 46004, 65550, 86227, 187891, 208568, 228114, 230299, 248791, 250976, 253441, 274118] (by decide +kernel) z2 r3 (by decide +kernel)
  have z4 := sparse_crt_merge t 392863 17 [0, 20677, 23142, 25327, 43819, 46004, 65550, 86227, 187891, 208568, 228114, 230299, 248791, 250976, 253441, 274118] [0, 6] [0, 230299, 580754, 641654, 811053, 871953, 1222408, 1452707, 1571452, 1801751, 2152206, 2382505, 2585292, 2815591, 3163581, 3166046, 3393880, 3396345, 3744335, 3974634, 4156744, 4387043, 4735033, 4737498, 4965332, 4967797, 5315787, 5546086, 5748873, 5979172, 6329627, 6559926] (by decide +kernel) z3 r4 (by decide +kernel)
  have ht : t%6678671 = t := Nat.mod_eq_of_lt (by omega)
  rw [ht] at z4
  have last : ∀ u ∈ [0, 230299, 580754, 641654, 811053, 871953, 1222408, 1452707, 1571452, 1801751, 2152206, 2382505, 2585292, 2815591, 3163581, 3166046, 3393880, 3396345, 3744335, 3974634, 4156744, 4387043, 4735033, 4737498, 4965332, 4967797, 5315787, 5546086, 5748873, 5979172, 6329627, 6559926], 0 < u → u ≤ 3397490 →
      u%13 ∈ [0, 3, 6, 9] → u%11 ∈ [0, 2, 5, 8] → u%5 ∈ [0, 2] → False := by decide +kernel
  exact last t z4 hp hb r5 r6 r7

#print axioms live12_crt_rejects
end Erdos287
