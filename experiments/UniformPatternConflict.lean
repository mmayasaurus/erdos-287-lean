module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem unique109Short : ∀ ks∈choices (List.range' 1 8),
    (ks.map (fun c=>840/c)).sum%109=0 → ks∈[[],[3,4,5,8]] := by decide +kernel
theorem unique89Short : ∀ ks∈choices (List.range' 1 7),
    (ks.map (fun c=>420/c)).sum%89=0 → ks∈[[],[2,4,6,7]] := by decide +kernel
/-- Two uniform pattern families meet at adjacent omitted sites, even though
neither row is entirely forbidden. -/
theorem uniform_two_pattern_conflict (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,11881≤d) (hhi : ∀ d∈xs,d≤63367)
    (hl : ∃ d∈xs,d≤23762) (hr : ∃ d∈xs,23763≤d) : False := by
  have h109 := uniform_row_patterns xs 109 1 1 8 840 [[],[3,4,5,8]]
    (by decide) (by decide +kernel) unique109Short hg hpos he
    (by intro d hd; have := hlo d hd; norm_num; omega)
    (by intro d hd; have := hhi d hd; norm_num; omega)
  have h89 := uniform_row_patterns xs 89 1 1 7 420 [[],[2,4,6,7]]
    (by decide) (by decide +kernel) unique89Short hg hpos he
    (by intro d hd; have := hlo d hd; norm_num; omega)
    (by intro d hd; have := hhi d hd; norm_num; omega)
  have hA : 23762∉xs := by
    intro hm
    have h := (quotientRow_mem xs (109^2) 2 (by decide)).mpr (by simpa using hm)
    rcases List.mem_cons.mp h109 with e|e
    · rw [e] at h; simp at h
    · have e' : quotientRow xs (109^2)=[3,4,5,8] := by simpa using e
      rw [e'] at h; simp at h
  have hB : 23763∉xs := by
    intro hm
    have h := (quotientRow_mem xs (89^2) 3 (by decide)).mpr (by simpa using hm)
    rcases List.mem_cons.mp h89 with e|e
    · rw [e] at h; simp at h
    · have e' : quotientRow xs (89^2)=[2,4,6,7] := by simpa using e
      rw [e'] at h; simp at h
  exact (interior_pair_present xs 23762 hg hl hr).elim hA hB
#print axioms uniform_two_pattern_conflict
end Erdos287
