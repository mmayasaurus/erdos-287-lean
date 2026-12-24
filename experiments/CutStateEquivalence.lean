module
public import CutSingleton
@[expose] public section
namespace Erdos287

/-- Rationals below a fixed prime-power denominator level form
an additive subgroup (the elementary p-local state space). -/
theorem low_level_add (r s : Rat) (p e : Nat) (hp : p.Prime)
    (hr : ¬p^e∣r.den) (hs : ¬p^e∣s.den) : ¬p^e∣(r+s).den := by
  intro h
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero r.den_nz s.den_nz)).mp
    (dvd_trans h (Rat.add_den_dvd_lcm _ _))
  rw [Nat.factorization_lcm r.den_nz s.den_nz] at hv
  rcases le_max_iff.mp hv with hl|hh
  · exact hr ((hp.pow_dvd_iff_le_factorization r.den_nz).mpr hl)
  · exact hs ((hp.pow_dvd_iff_le_factorization s.den_nz).mpr hh)

theorem low_level_sub (r s : Rat) (p e : Nat) (hp : p.Prime)
    (hr : ¬p^e∣r.den) (hs : ¬p^e∣s.den) : ¬p^e∣(r-s).den := by
  intro h
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero r.den_nz s.den_nz)).mp
    (dvd_trans h (Rat.sub_den_dvd_lcm _ _))
  rw [Nat.factorization_lcm r.den_nz s.den_nz] at hv
  rcases le_max_iff.mp hv with hl|hh
  · exact hr ((hp.pow_dvd_iff_le_factorization r.den_nz).mpr hl)
  · exact hs ((hp.pow_dvd_iff_le_factorization s.den_nz).mpr hh)

/-- Two prefix sums with the same local state have exactly the
same row completions, not merely the same active level. -/
theorem local_completion_iff (r s t : Rat) (p e : Nat) (hp : p.Prime)
    (h : ¬p^e∣(r-s).den) :
    (¬p^e∣(r+t).den) ↔ (¬p^e∣(s+t).den) := by
  constructor
  · intro hr
    have hh := low_level_sub (r+t) (r-s) p e hp hr h
    rwa [show r+t-(r-s)=s+t by ring] at hh
  · intro hs
    have hh := low_level_add (s+t) (r-s) p e hp hs h
    rwa [show s+t+(r-s)=r+t by ring] at hh

/-- Conversely, a common successful row completion implies equal
local states. Distinct states therefore have disjoint completion
sets at that level, even when both have the same active factors. -/
theorem common_completion_same_state (r s t : Rat) (p e : Nat) (hp : p.Prime)
    (hr : ¬p^e∣(r+t).den) (hs : ¬p^e∣(s+t).den) :
    ¬p^e∣(r-s).den := by
  have h := low_level_sub (r+t) (s+t) p e hp hr hs
  rwa [show r+t-(s+t)=r-s by ring] at h

theorem local_state_transport (r s t : Rat) (p e : Nat) :
    (¬p^e∣(r+t-(s+t)).den) ↔ (¬p^e∣(r-s).den) := by
  rw [show r+t-(s+t)=r-s by ring]

/-- A successful common suffix would imply exact equality of two
prefix masses. For a local subset of levels it already imposes the
corresponding rational difference constraints. -/
theorem common_suffix_local_state (A A' B : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e) (hB : ∀ d∈B,0<d)
    (hs : unitSum (A++B)=1) (hs' : unitSum (A'++B)=1) :
    ¬p^e∣(unitSum A-unitSum A').den := by
  have h := future_row_completion A B p e hp he hB hs
  have h' := future_row_completion A' B p e hp he hB hs'
  rw [unitSum_append] at h h'
  exact common_completion_same_state _ _ _ p e hp h h'

#print axioms low_level_add
#print axioms low_level_sub
#print axioms local_completion_iff
#print axioms common_completion_same_state
#print axioms local_state_transport
#print axioms common_suffix_local_state
end Erdos287

namespace Erdos287
/-- A p-local state depends only on the terms carrying the level.
This supports reusing a row automaton across different complete
prefixes, even when their real-valued masses differ. -/
theorem prefix_state_row_only (A : List Nat) (p e : Nat) (hp : p.Prime)
    (he : 0<e) (hA : ∀ d∈A,0<d) :
    ¬p^e∣(unitSum A-unitSum (A.filter (fun d=>decide (p^e∣d)))).den := by
  let C := A.filter (fun d=>decide (p^e∣d))
  let D := A.filter (fun d=> !decide (p^e∣d))
  have hsp := packet_filter_split A (fun d=>decide (p^e∣d))
  change unitSum A=unitSum C+unitSum D at hsp
  change ¬p^e∣(unitSum A-unitSum C).den
  rw [hsp,show unitSum C+unitSum D-unitSum C=unitSum D by ring]
  intro h
  obtain ⟨d,hd,hdiv⟩ := unitSum_prime_power_has_site D p e hp he
    (fun d hd=>hA d (List.mem_filter.mp hd).1) h
  have hh := (List.mem_filter.mp hd).2
  simp [hdiv] at hh

/-- A carrier-free block never changes the local state, even if
its own reciprocal sum is nonzero. -/
theorem empty_band_state (A B : List Nat) (p e : Nat) (hp : p.Prime)
    (he : 0<e) (hB : ∀ d∈B,0<d) (hn : ∀ d∈B,¬p^e∣d) :
    ¬p^e∣(unitSum (A++B)-unitSum A).den := by
  rw [unitSum_append,show unitSum A+unitSum B-unitSum A=unitSum B by ring]
  intro h
  obtain ⟨d,hd,hdiv⟩ := unitSum_prime_power_has_site B p e hp he hB h
  exact hn d hd hdiv

/-- A band with exactly one carrier changes the local state;
any suffix that repairs one of the two cuts cannot repair both
unless that carrier is included in the appropriate completion. -/
theorem single_carrier_band_state (A B : List Nat) (p e d : Nat)
    (hp : p.Prime) (he : 0<e) (hd : 0<d) (hdiv : p^e∣d)
    (hB : ∀ b∈B,0<b) (hn : ∀ b∈B,¬p^e∣b) :
    p^e∣(unitSum (A++d::B)-unitSum A).den := by
  rw [unitSum_append,show unitSum A+unitSum (d::B)-unitSum A=unitSum (d::B) by ring]
  exact unitSum_unique_prime_power_survives d p e B hp he hd hB hdiv hn

theorem single_carrier_no_common_completion (A B : List Nat) (t : Rat)
    (p e d : Nat) (hp : p.Prime) (he : 0<e) (hd : 0<d) (hdiv : p^e∣d)
    (hB : ∀ b∈B,0<b) (hn : ∀ b∈B,¬p^e∣b)
    (h1 : ¬p^e∣(unitSum (A++d::B)+t).den)
    (h2 : ¬p^e∣(unitSum A+t).den) : False :=
  common_completion_same_state _ _ _ p e hp h1 h2
    (single_carrier_band_state A B p e d hp he hd hdiv hB hn)

#print axioms prefix_state_row_only
#print axioms empty_band_state
#print axioms single_carrier_band_state
#print axioms single_carrier_no_common_completion
end Erdos287
