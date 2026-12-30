import CompactTinyAnchors
import CompactMixedPoolNear
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem small_supported_dvd_six (d:ℕ) (hd:0<d) (hlarge:∀ q:ℕ,q.Prime→3<q→¬q∣d)
    (h4:¬4∣d) (h9:¬9∣d):d∣6 := by
  apply (Nat.factorization_le_iff_dvd hd.ne' (by decide:6≠0)).mp
  intro q
  have h2:(2:ℕ).Prime:=by decide
  have h3:(3:ℕ).Prime:=by decide
  by_cases h:q=2
  · subst q
    have hh:¬2≤d.factorization 2:=by
      intro h
      exact h4 ((h2.pow_dvd_iff_le_factorization hd.ne').mpr h)
    have hf:(6:ℕ).factorization 2=1:=by decide +kernel
    omega
  by_cases h':q=3
  · subst q
    have hh:¬2≤d.factorization 3:=by
      intro h
      exact h9 ((h3.pow_dvd_iff_le_factorization hd.ne').mpr h)
    have hf:(6:ℕ).factorization 3=1:=by decide +kernel
    omega
  have hz:d.factorization q=0:=by
    by_cases hq:q.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      exact hlarge q hq (by have :=hq.two_le;omega)
    · exact Nat.factorization_eq_zero_of_not_prime d hq
  rw [hz]
  exact Nat.zero_le _

theorem tiny_three_avoid_five_anchor (B e f:ℕ)
    (hlo:94*3^(e+1)<100*B) (hhi:100*B<99*3^(e+1)) (hB:1000≤B)
    (hper:12∣f+1):5^f-1∉tinyRow 3 e ∧ 5^f+1∉tinyRow 3 e := by
  have hh:=five_anchor_small_moduli f hper
  constructor
  · intro hd
    exact hh.1 (tiny_row_geometry B 3 e (Or.inl rfl) hlo hhi hB _ hd).2.2.2.1
  · intro hd
    have hg:=tiny_row_geometry B 3 e (Or.inl rfl) hlo hhi hB _ hd
    have h6:=small_supported_dvd_six (5^f+1) (by omega) hg.2.2.2.2 hh.2.2 hh.2.1
    have :=Nat.le_of_dvd (by decide:0<6) h6
    omega

/-- Every two consecutive sites of the combined pool are separated,
when the two optional odd sites have their adjacent even sites protected. -/
theorem two_odd_pool_separated (U:Finset ℕ) (x y:ℕ)
    (hpar:∀ d∈U,Even d∨d=x∨d=y)
    (hx: x-1∉U∧x+1∉U) (hy:y-1∉U∧y+1∉U):
    ∀ d∈U,d+1∉U := by
  intro d hd hn
  rcases hpar d hd with he|rfl|rfl
  · rcases hpar (d+1) hn with hne|h|h
    · obtain ⟨k,hk⟩:=he
      obtain ⟨l,hl⟩:=hne
      omega
    · have h':x-1=d:=by omega
      exact hx.1 (h'.symm ▸ hd)
    · have h':y-1=d:=by omega
      exact hy.1 (h'.symm ▸ hd)
  · exact hx.2 hn
  · exact hy.2 hn

#print axioms small_supported_dvd_six
#print axioms tiny_three_avoid_five_anchor
#print axioms two_odd_pool_separated
end Erdos287.FreeLayerLift
