import CompactAdaptedAnchorAvoid
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
theorem old_row_avoids_anchors_small_period (H B p:ℕ) (e:ℕ→ℕ) (hp:p∈oddFamily H)
    (h3:3∈oddFamily H) (h5:5∈oddFamily H)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B)
    (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hB:1000≤B) (hpos:∀ p∈oddFamily H,0<e p)
    (hper3:12∣e 3+1) (hper5:12∣e 5+1)
    (hperq3:∀ q∈oddFamily H,q-1∣e 3+1) (hperq5:∀ q∈oddFamily H,q-1∣e 5+1)
    (d:ℕ) (hOld:d∈oddRow H e p) (hpd:p∣d):d∉anchorSet e := by
  -- Existing rows have direct arithmetic protection for all four anchors.
  have hown:¬p∣p^(e p)+1 ∧ ¬p∣(p^(e p)-1):=by
    have hp':=(oddFamily_props H p hp).1
    have hdiv:p∣p^(e p):=dvd_pow_self p (hpos p hp).ne'
    have hpos':1≤p^(e p):=by have :=pow_pos hp'.pos (e p);omega
    constructor
    · intro h
      have hh:p∣1:=(Nat.dvd_add_iff_right (n:=1) hdiv).mpr h
      have :=Nat.le_of_dvd (by decide:0<1) hh
      have :=hp'.two_le
      omega
    · intro h
      have he:p^(e p)-1+1=p^(e p):=by omega
      have hh:p∣1:=(Nat.dvd_add_iff_right (n:=1) h).mpr (he.symm ▸ hdiv)
      have :=Nat.le_of_dvd (by decide:0<1) hh
      have :=hp'.two_le
      omega
  have h3f:=three_anchor_avoid_five (e 3) (dvd_trans (by decide:4∣12) hper3)
  have h5f:=tiny_three_avoid_five_anchor B (e 3) (e 5) (hlo 3 h3) (hhi 3 h3) hB hper5
  intro hk
  simp [anchorSet] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · by_cases hp3:p=3
    · subst p;exact hown.2 hpd
    by_cases hp5:p=5
    · subst p;exact h3f.2 hpd
    have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim hp3 hp5
    exact (prime_anchor_avoid 3 p (e 3) (Or.inl rfl) (oddFamily_props H p hp).1 h7 (hperq3 p hp)).2 hpd
  · by_cases hp3:p=3
    · subst p;exact hown.1 hpd
    by_cases hp5:p=5
    · subst p;exact h3f.1 hpd
    have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim hp3 hp5
    exact (prime_anchor_avoid 3 p (e 3) (Or.inl rfl) (oddFamily_props H p hp).1 h7 (hperq3 p hp)).1 hpd
  · by_cases hp3:p=3
    · subst p;exact h5f.1 (by simpa [oddRow] using hOld)
    by_cases hp5:p=5
    · subst p;exact hown.2 hpd
    have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim hp3 hp5
    exact (prime_anchor_avoid 5 p (e 5) (Or.inr rfl) (oddFamily_props H p hp).1 h7 (hperq5 p hp)).2 hpd
  · by_cases hp3:p=3
    · subst p;exact h5f.2 (by simpa [oddRow] using hOld)
    by_cases hp5:p=5
    · subst p;exact hown.1 hpd
    have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim hp3 hp5
    exact (prime_anchor_avoid 5 p (e 5) (Or.inr rfl) (oddFamily_props H p hp).1 h7 (hperq5 p hp)).1 hpd
#print axioms old_row_avoids_anchors_small_period
end Erdos287.FreeLayerLift.AdaptedMenuFamily
