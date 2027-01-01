import XingDyadicAlignedSupply
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Ordinary PNT in a fixed relative band supplies enough primes for
the variable-length product construction, even after removing one
prescribed prime and 2. -/
theorem xing_dyadic_prime_pool :
    ∃ J:ℕ,∀ j≥J,∀ q:ℕ,∃ P:Finset ℕ,
      (2:ℝ)^j/4 ≤ ((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
      ∀ p∈P,p.Prime∧Odd p∧p≠q∧2^j≤p∧p≤2^(j+1) := by
  classical
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/2:ℝ) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 2,?_⟩
  intro j hj q
  have h2:j≥2:=le_trans (le_max_right _ _) hj
  have hjB:B≤j:=le_trans (le_max_left _ _) hj
  have hb':B≤2^(j+1):=hjB.trans ((Nat.le_succ j).trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
  obtain ⟨O,hO,hp⟩:=hB (2^(j+1)) hb'
  let P:Finset ℕ:= (O.erase q).erase 2
  have hcard:O.card≤P.card+2:=by
    have h1:O.card≤(O.erase q).card+1:=by
      by_cases hq:q∈O
      · exact (Finset.card_erase_add_one hq).ge 
      · simp [Finset.erase_eq_of_notMem hq]
    have h2:(O.erase q).card≤P.card+1:=by
      by_cases h:2∈O.erase q
      · have hh:=Finset.card_erase_add_one h
        dsimp [P]; omega
      · simp [P,Finset.erase_eq_of_notMem h]
    omega
  refine ⟨P,?_,?_⟩
  · have hlog:0≤Real.log (2^(j+1):ℕ):=Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (j+1) 2 (by decide))
    have hr:((O.card:ℕ):ℝ)≤((P.card+2:ℕ):ℝ):=by exact_mod_cast hcard
    have hm:=mul_le_mul_of_nonneg_right hr hlog
    have hO' : (2:ℝ)^j /4 ≤ (O.card:ℝ)*Real.log ((2^(j+1):ℕ):ℝ) := by
      have he : ((2^(j+1):ℕ):ℝ) = (2:ℝ)^j*2 := by push_cast; rw [pow_succ]
      rw [he] at hO
      rw [he]
      have hp : 0≤(2:ℝ)^j := by positivity
      linarith
    exact hO'.trans hm
  · intro p hpP
    obtain ⟨hp2,hpq⟩:=Finset.mem_erase.mp hpP
    obtain ⟨hpq',hpO⟩:=Finset.mem_erase.mp hpq
    obtain ⟨hprime,hlo,hhi⟩:=hp p hpO
    simp only [one_mul] at hhi
    refine ⟨hprime,?_,hpq',?_,by exact_mod_cast hhi⟩
    · rcases hprime.eq_two_or_odd with h|h
      · exact False.elim (hp2 h)
      · exact Nat.odd_iff.mpr h
    · push_cast at hlo
      rw [pow_succ] at hlo
      have hh:(2:ℝ)^j≤p:=by linarith
      exact_mod_cast hh

#print axioms xing_dyadic_prime_pool
end Erdos287
