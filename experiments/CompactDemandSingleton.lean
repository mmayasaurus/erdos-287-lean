import CompactDemandAutoContact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem short_row_singleton_forbidden (p a b i:ℕ) [Fact p.Prime] (S:Finset ℕ)
    (ha:0 < a) (hb:b < p^2) (hS:S⊆Finset.Icc a b)
    (h:(∑ d∈S,(1:ℚ)/d)=1) (hrow:shortRow p a b={i}):
    p*i∉S := by
  classical
  have hp:0 < p:=(Fact.out : p.Prime).pos
  intro hd
  obtain ⟨T,hT,hmem,hzero⟩:=short_interval_zero p a b S ha hb hS h
  have hi:i∈shortRow p a b:=by simp [hrow]
  have hiT:i∈T:=hmem i hi hd
  have he:T={i}:=Finset.Subset.antisymm (hrow ▸ hT) (Finset.singleton_subset_iff.mpr hiT)
  rw [he,Finset.sum_singleton] at hzero
  have hcast:(shortInverse p i:ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ p).mpr hzero
  unfold shortInverse at hcast
  rw [ZMod.natCast_zmod_val] at hcast
  have hI:=short_row_bounds p a b ha i hi
  have hip:i < p:=hI.2.1.trans_lt ((Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith only [hb]))
  have hi0:(i:ZMod p)≠0:=by
    intro hh
    exact (not_le_of_gt hip) (Nat.le_of_dvd hI.1 ((ZMod.natCast_eq_zero_iff _ p).mp hh))
  exact (inv_ne_zero hi0) hcast

theorem short_row_example_7_50 (S:Finset ℕ) (hS:S⊆Finset.Icc 7 50)
    (h:(∑ d∈S,(1:ℚ)/d)=1) (hg:∀ d,7≤d→d < 50→d∈S∨d+1∈S):
    False := by
  letI : Fact (Nat.Prime 43):=⟨by decide⟩
  have h43:43*1∉S:=short_row_singleton_forbidden 43 7 50 1 S (by decide) (by decide) hS h (by decide +kernel)
  have h44:44∈S:=(hg 43 (by decide) (by decide)).resolve_left (by simpa using h43)
  letI : Fact (Nat.Prime 11):=⟨by decide⟩
  obtain ⟨T,hT,hmem,hzero⟩:=short_interval_zero 11 7 50 S (by decide) (by decide) hS h
  have hrow:shortRow 11 7 50={1,2,3,4}:=by decide +kernel
  have h4:4∈T:=hmem 4 (by rw [hrow];decide) (by simpa using h44)
  have hbad:∀ T∈(shortRow 11 7 50).powerset,4∈T→¬11∣∑ i∈T,shortInverse 11 i:=by decide +kernel
  exact hbad T (Finset.mem_powerset.mpr hT) h4 hzero

#print axioms short_row_singleton_forbidden
#print axioms short_row_example_7_50
end Erdos287
