import ProtectedLCMDigit
open scoped BigOperators
namespace Erdos287
/-- A unique maximal prime carrier survives in the cleared numerator.
Adding a grid correction with denominator not containing that prime
cannot clear it. -/
theorem unique_prime_nonzero_sum (S:Finset ℕ) (D p d:ℕ)
    (hd:d∈S) (hzero:∀ n∈S,n≠d→p∣D/n)
    (hnon:¬p∣D/d) :
    ¬p∣∑ n∈S,D/n := by
  intro hs
  have hr:p∣∑ n∈S.erase d,D/n:=Finset.dvd_sum (fun n hn=>
    hzero n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn))
  have he:=Finset.sum_erase_add S (fun n=>D/n) hd
  rw [←he] at hs
  have hh : p ∣ (∑ n∈S.erase d,D/n)+D/d := hs
  exact hnon ((Nat.dvd_add_iff_left hr).mpr (by simpa [Nat.add_comm] using hh))

#print axioms unique_prime_nonzero_sum
end Erdos287
