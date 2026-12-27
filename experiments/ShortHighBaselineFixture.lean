import CompactProtectedGeometry
import Mathlib.NumberTheory.Divisors
open scoped BigOperators
namespace Erdos287

/-- [8,20] admits no gap-safe selection passing these two short
highest-power rows: 16 and 17 each have a single carrier. -/
theorem short_high_baseline_conflict (A:Finset ℕ)
    (hA:A⊆Finset.Icc 8 20) (hg:compactGapSafe A 8 20)
    (h2:(∑ d∈A,232792560/d)%2=0)
    (h17:(∑ d∈A,232792560/d)%17=0) : False := by
  classical
  have h16:16∉A:=by
    intro hm
    have hsub:A.erase 16⊆Finset.Icc 8 20\{16}:=by
      intro d hd
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      exact ⟨hA (Finset.mem_erase.mp hd).2,(Finset.mem_erase.mp hd).1⟩
    have hvals:∀ d∈Finset.Icc 8 20\{16},2∣232792560/d:=by decide
    have hs:2∣∑ d∈A.erase 16,232792560/d:=Finset.dvd_sum fun d hd=>hvals d (hsub hd)
    have he:∑ d∈A,232792560/d=(∑ d∈A.erase 16,232792560/d)+232792560/16:=by
      rw [←Finset.sum_erase_add _ _ hm]
    have hd:2∣∑ d∈A,232792560/d:=Nat.dvd_of_mod_eq_zero h2
    rw [he] at hd
    have hh:=Nat.dvd_sub hd hs
    norm_num at hh
  have h17no:17∉A:=by
    intro hm
    have hsub:A.erase 17⊆Finset.Icc 8 20\{17}:=by
      intro d hd
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      exact ⟨hA (Finset.mem_erase.mp hd).2,(Finset.mem_erase.mp hd).1⟩
    have hvals:∀ d∈Finset.Icc 8 20\{17},17∣232792560/d:=by decide
    have hs:17∣∑ d∈A.erase 17,232792560/d:=Finset.dvd_sum fun d hd=>hvals d (hsub hd)
    have he:∑ d∈A,232792560/d=(∑ d∈A.erase 17,232792560/d)+232792560/17:=by
      rw [←Finset.sum_erase_add _ _ hm]
    have hd:17∣∑ d∈A,232792560/d:=Nat.dvd_of_mod_eq_zero h17
    rw [he] at hd
    have hh:=Nat.dvd_sub hd hs
    norm_num at hh
  exact (hg.2.2 16 (by decide) (by decide)).elim h16 h17no

/-- Every individual maximal high row in the fixture is satisfiable
with the endpoints retained; the same endpoint-only mask passes
all these arithmetic checks, but not the gap condition. -/
theorem fixture_short_high_individually_pass :
    let A:Finset ℕ:={8,20}
    ∀ q∈({2,3,7,11,13,17,19}:Finset ℕ),(∑ d∈A,232792560/d)%q=0 := by decide

#print axioms short_high_baseline_conflict
#print axioms fixture_short_high_individually_pass
end Erdos287
