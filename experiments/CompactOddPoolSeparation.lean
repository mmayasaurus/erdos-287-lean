import CompactOddJoint
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem odd_pool_separation (H B:ℕ) (e:ℕ→ℕ)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B)
    (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1)) (hB:1000≤B)
    (hper:∀ p∈oddFamily H,12∣e p+1)
    (hperq:∀ p∈oddFamily H,∀ q∈oddFamily H,q-1∣e p+1)
    (h3:3∈oddFamily H) (h5:5∈oddFamily H):
    ∀ d∈(oddFamily H).biUnion (oddRow H e),d+1∉(oddFamily H).biUnion (oddRow H e) := by
  let U:=(oddFamily H).biUnion (oddRow H e)
  have hg:∀ p∈oddFamily H,∀ d∈oddRow H e p,
    (B+4)/5<d ∧ d<B ∧ (Even d∨(p=3∧d=3^(e 3))∨(p=5∧d=5^(e 5))) ∧ p∣d ∧ (∀ q:ℕ,q.Prime→p<q→¬q∣d):=
    fun p hp d hd=>odd_row_geometry H B e p hp (hlo p hp) (hhi p hp) hB d hd
  have hpar:∀ d∈U,Even d∨d=3^(e 3)∨d=5^(e 5):=by
    intro d hd
    obtain ⟨p,hp,hh⟩:=Finset.mem_biUnion.mp hd
    rcases (hg p hp d hh).2.2.1 with he|he|he
    · exact Or.inl he
    · exact Or.inr (Or.inl he.2)
    · exact Or.inr (Or.inr he.2)
  have hown:∀ p∈oddFamily H, ¬p∣p^(e p)+1 ∧ ¬p∣(p^(e p)-1):=by
    intro p hp
    have hpr:= (oddFamily_props H p hp).1
    have hp0:0<e p:=by
      by_contra! h; have he:e p=0:=by omega
      have hh:=hper p hp
      rw [he,zero_add] at hh
      have :=Nat.le_of_dvd (by decide:0<1) hh
      omega
    have hdiv:p∣p^(e p):=dvd_pow_self p hp0.ne'
    have hpos:1≤p^(e p):=by have :=pow_pos hpr.pos (e p);omega
    constructor
    · intro h
      have hd:p∣1:=(Nat.dvd_add_iff_right (n:=1) hdiv).mpr h
      have :=Nat.le_of_dvd (by decide:0<1) hd
      have :=hpr.two_le
      omega
    · intro h
      have he:p^(e p)-1+1=p^(e p):=by omega
      have hd:p∣1:=(Nat.dvd_add_iff_right (n:=1) h).mpr (he.symm ▸ hdiv)
      have :=Nat.le_of_dvd (by decide:0<1) hd
      have :=hpr.two_le
      omega
  have hx:3^(e 3)-1∉U∧3^(e 3)+1∉U:=by
    have hf:=three_anchor_avoid_five (e 3) (by exact dvd_trans (by decide:4∣12) (hper 3 h3))
    constructor <;> intro hd
    · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      have hh: p∣3^(e 3)-1:=(hg p hp _ hd).2.2.2.1
      by_cases he:p=3
      · subst p;exact (hown 3 hp).2 hh
      by_cases he':p=5
      · subst p;exact hf.2 hh
      have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim he he'
      exact (prime_anchor_avoid 3 p (e 3) (Or.inl rfl) (oddFamily_props H p hp).1 h7 (hperq 3 h3 p hp)).2 hh
    · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      have hh: p∣3^(e 3)+1:=(hg p hp _ hd).2.2.2.1
      by_cases he:p=3
      · subst p;exact (hown 3 hp).1 hh
      by_cases he':p=5
      · subst p;exact hf.1 hh
      have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim he he'
      exact (prime_anchor_avoid 3 p (e 3) (Or.inl rfl) (oddFamily_props H p hp).1 h7 (hperq 3 h3 p hp)).1 hh
  have hy:5^(e 5)-1∉U∧5^(e 5)+1∉U:=by
    have hf:=tiny_three_avoid_five_anchor B (e 3) (e 5) (hlo 3 h3) (hhi 3 h3) hB (hper 5 h5)
    constructor <;> intro hd
    · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      have hh: p∣5^(e 5)-1:=(hg p hp _ hd).2.2.2.1
      by_cases he:p=3
      · subst p;exact hf.1 (by simpa [oddRow] using hd)
      by_cases he':p=5
      · subst p;exact (hown 5 hp).2 hh
      have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim he he'
      exact (prime_anchor_avoid 5 p (e 5) (Or.inr rfl) (oddFamily_props H p hp).1 h7 (hperq 5 h5 p hp)).2 hh
    · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      have hh: p∣5^(e 5)+1:=(hg p hp _ hd).2.2.2.1
      by_cases he:p=3
      · subst p;exact hf.2 (by simpa [oddRow] using hd)
      by_cases he':p=5
      · subst p;exact (hown 5 hp).1 hh
      have h7:7≤p:=by by_contra! h;exact (oddFamily_small H p hp (by omega)).elim he he'
      exact (prime_anchor_avoid 5 p (e 5) (Or.inr rfl) (oddFamily_props H p hp).1 h7 (hperq 5 h5 p hp)).1 hh
  exact two_odd_pool_separated U _ _ hpar hx hy

#print axioms odd_pool_separation
end Erdos287.FreeLayerLift
