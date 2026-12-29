import PengSharedEdgeCRT
namespace Erdos287

/-- Once two edges have been merged, a third compatible constraint
is exactly one more gcd test against the combined period. -/
theorem peng_three_edge_translation (a b c d e f:ℕ)
    (hd:0<d) (he:0<e) (hf:0<f)
    (h:a ≡ b [MOD Nat.gcd d e]) :
    (∃ u:ℕ,0<u ∧ d∣u+a ∧ e∣u+b ∧ f∣u+c) ↔
      (Nat.chineseRemainder' h:ℕ) ≡ c [MOD Nat.gcd (Nat.lcm d e) f] := by
  let z := Nat.chineseRemainder' h
  have hL : 0<Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')
  have hmerge (u:ℕ) : (d∣u+a ∧ e∣u+b) ↔ Nat.lcm d e∣u+(z:ℕ) := by
    constructor
    · rintro ⟨h1,h2⟩
      have h1' : u+(z:ℕ) ≡ 0 [MOD d] :=
        (z.prop.1.add_left u).trans (Nat.modEq_zero_iff_dvd.mpr h1)
      have h2' : u+(z:ℕ) ≡ 0 [MOD e] :=
        (z.prop.2.add_left u).trans (Nat.modEq_zero_iff_dvd.mpr h2)
      exact Nat.modEq_zero_iff_dvd.mp (Nat.mod_lcm h1' h2')
    · intro hu
      have h1: d∣u+(z:ℕ) := (Nat.dvd_lcm_left d e).trans hu
      have h2: e∣u+(z:ℕ) := (Nat.dvd_lcm_right d e).trans hu
      exact ⟨Nat.modEq_zero_iff_dvd.mp ((z.prop.1.symm.add_left u).trans (Nat.modEq_zero_iff_dvd.mpr h1)),
        Nat.modEq_zero_iff_dvd.mp ((z.prop.2.symm.add_left u).trans (Nat.modEq_zero_iff_dvd.mpr h2))⟩
  rw [←peng_two_edge_translation (z:ℕ) c (Nat.lcm d e) f hL hf]
  constructor
  · rintro ⟨u,hu,h1,h2,h3⟩
    exact ⟨u,hu,(hmerge u).mp ⟨h1,h2⟩,h3⟩
  · rintro ⟨u,hu,h1,h2⟩
    obtain ⟨ha,hb⟩:=(hmerge u).mpr h1
    exact ⟨u,hu,ha,hb,h2⟩
#print axioms peng_three_edge_translation
end Erdos287
