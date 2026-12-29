import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
namespace Erdos287
/-- Two edge constraints on the translation in Peng's construction
need not have coprime differences. Their exact compatibility test is
the congruence of the starting labels modulo their gcd. -/
theorem peng_two_edge_translation (a b d e:ℕ) (hd:0<d) (he:0<e) :
    (∃ u:ℕ,0<u ∧ d∣u+a ∧ e∣u+b) ↔ a ≡ b [MOD Nat.gcd d e] := by
  constructor
  · rintro ⟨u,hu,hda,heb⟩
    have h1 : u+a ≡ 0 [MOD Nat.gcd d e] :=
      (Nat.modEq_zero_iff_dvd.mpr hda).of_dvd (Nat.gcd_dvd_left d e)
    have h2 : u+b ≡ 0 [MOD Nat.gcd d e] :=
      (Nat.modEq_zero_iff_dvd.mpr heb).of_dvd (Nat.gcd_dvd_right d e)
    exact Nat.ModEq.add_left_cancel' u (h1.trans h2.symm)
  · intro h
    let L := Nat.lcm d e
    let z := Nat.chineseRemainder' h
    have hz : (z:ℕ)<L := Nat.chineseRemainder'_lt_lcm h hd.ne' he.ne'
    let u := L-(z:ℕ)
    have hu : 0<u := by dsimp [u];omega
    have hL : u+(z:ℕ)=L := by dsimp [u];omega
    have h1 : u+a ≡ u+(z:ℕ) [MOD d] := z.prop.1.symm.add_left u
    have h2 : u+b ≡ u+(z:ℕ) [MOD e] := z.prop.2.symm.add_left u
    rw [hL] at h1 h2
    exact ⟨u,hu,Nat.modEq_zero_iff_dvd.mp (h1.trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_lcm_left d e))),
      Nat.modEq_zero_iff_dvd.mp (h2.trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_lcm_right d e)))⟩

/-- Incident edges already share a residue modulo the gcd of
their differences. Thus no collision-avoidance hypothesis is needed
for an incident pair in the translation test. -/
theorem peng_incident_edge_compatible (a b c:ℕ) (hab:a<b) (hac:a<c) :
    ∃ u:ℕ,0<u ∧ (b-a)∣u+a ∧ (c-a)∣u+a :=
  (peng_two_edge_translation a a (b-a) (c-a) (by omega) (by omega)).mpr (Nat.ModEq.refl _)

/-- Repeated parallel gaps at different starting points are allowed
precisely when their start labels agree modulo the common gap. -/
theorem peng_repeated_edge_translation (a b d:ℕ) (hd:0<d) :
    (∃ u:ℕ,0<u ∧ d∣u+a ∧ d∣u+b) ↔ a ≡ b [MOD d] := by
  simpa using peng_two_edge_translation a b d d hd hd
#print axioms peng_two_edge_translation
#print axioms peng_incident_edge_compatible
#print axioms peng_repeated_edge_translation
end Erdos287
