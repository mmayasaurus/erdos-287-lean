module

public import DyadicNarrowCarry

@[expose] public section


namespace Erdos287

/-- A forbidden consecutive pair blocks the entire chain when both labels are
inside the harmonic reach of the permitted maximum. -/
theorem internal_pair_of_harmonic_cap (xs : List Nat) (M U n : Nat)
    (hg : smallGaps xs) (hp : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hm : M ∈ xs) (hb : ∀ d ∈ xs, d ≤ U) (hlo : n ≤ M)
    (hcap : U ≤ 173*(n/64)) (hB : 0 < n/64)
    (ha : n ∉ xs) (hc : n+1 ∉ xs) : False := by
  obtain ⟨d,hd,hdl⟩ := harmonic_low_member n U xs (smallGaps_nodup _ hg)
    hB hcap hb hp he
  have hl : d < n := Nat.lt_of_le_of_ne hdl (fun e => ha (e ▸ hd))
  have hr : n+1 < M := by
    have h0 : M ≠ n := fun e => ha (e ▸ hm)
    have h1 : M ≠ n+1 := fun e => hc (e ▸ hm)
    omega
  exact no_internal_two_omissions xs n hg ⟨d,hd,hl⟩ ⟨M,hm,hr⟩ ha hc

/-- The second pair of holes may lie on either side of 3R, and the final
hole may lie on either side of 5R. -/
theorem dyadic_flexible_cascade (j U : Nat) (hj : 8 ≤ j)
    (hU : U < 7*2^j)
    (hole : ∀ xs M, Counterexample xs → M ∈ xs →
      (∀ d ∈ xs, d ≤ M) → M ≤ U →
      2^j+1 ∉ xs ∧ 2^j+2 ∉ xs ∧
      ((3*2^j+1 ∉ xs ∧ 3*2^j+2 ∉ xs) ∨ (3*2^j-2 ∉ xs ∧ 3*2^j-1 ∉ xs)) ∧
      (5*2^j+1 ∉ xs ∨ 5*2^j-1 ∉ xs)) :
    intervalExcluded (5*2^j) U := by
  intro xs M hx hm hmax hlo hhi
  obtain ⟨h1,h2,h3,h5⟩ := hole xs M hx hm hmax hhi
  obtain ⟨_,hp',hg,he⟩ := hx
  let R := 2^j
  change 5*R ≤ M at hlo
  change U < 7*R at hU
  change R+1 ∉ xs at h1
  change R+2 ∉ xs at h2
  change ((3*R+1 ∉ xs ∧ 3*R+2 ∉ xs) ∨ (3*R-2 ∉ xs ∧ 3*R-1 ∉ xs)) at h3
  change (5*R+1 ∉ xs ∨ 5*R-1 ∉ xs) at h5
  have hR : 256 ≤ R := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => Nat.zero_lt_of_lt (hp' d hd)
  have hb : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hmax d hd) hhi
  have right_holes (x : Nat) (hx : x+2 < M) (ha : x+1 ∉ xs) (hc : x+2 ∉ xs) :
      x ∉ xs := by
    intro hd
    exact no_internal_two_omissions xs (x+1) hg ⟨x,hd,by omega⟩
      ⟨M,hm,by omega⟩ ha (by simpa [Nat.add_assoc] using hc)
  have no1 := right_holes R (by omega) h1 h2
  have no3 : 3*R ∉ xs := by
    rcases h3 with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · exact right_holes (3*R) (by omega) ha hc
    · exact False.elim (internal_pair_of_harmonic_cap xs M U (3*R-2)
        hg hp he hm hb (by omega) (by omega) (by omega) ha (by
          rwa [show 3*R-2+1 = 3*R-1 by omega]))
  have equiv := dyadic_transfer_without_first j xs (by omega) hg hp
    (fun d hd => Nat.lt_of_le_of_lt (hb d hd) hU) he no1
  have no5 : 5*R ∉ xs := fun hd => no3 (equiv.mpr hd)
  rcases h5 with ha | ha
  · exact internal_pair_of_harmonic_cap xs M U (5*R) hg hp he hm hb hlo
      (by omega) (by omega) no5 ha
  · exact internal_pair_of_harmonic_cap xs M U (5*R-1) hg hp he hm hb
      (by omega) (by omega) (by omega) ha (by
        rwa [show 5*R-1+1=5*R by omega])

#print axioms dyadic_flexible_cascade
end Erdos287
