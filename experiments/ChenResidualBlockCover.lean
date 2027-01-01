import ChenResidualBlockGrid
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Every block capable of affecting the complement LCM contains
an entire prime-power carrier class. This selects useful block
tests without trying arbitrary tuples of free sites. -/
theorem residual_useful_block_contains_carrier (R T:Finset ℕ)
    (hR:∀ n∈R,0<n) (hT:T⊆R) (hne:R.lcm id≠(R\T).lcm id):
    ∃ p e:ℕ,p.Prime∧0<e∧(∃ n∈R,p^e∣n)∧
      ∀ n∈R,p^e∣n→n∈T := by
  have hL:0<R.lcm id:=by
    apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr (fun n hn=>(hR n hn).ne')
  have hG:0<(R\T).lcm id:=by
    apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr (fun n hn=>(hR n (Finset.mem_sdiff.mp hn).1).ne')
  have hg:(R\T).lcm id∣R.lcm id:=Finset.lcm_dvd (fun n hn=>Finset.dvd_lcm (Finset.mem_sdiff.mp hn).1)
  have hnot:¬R.lcm id∣(R\T).lcm id:=fun h=>hne (Nat.dvd_antisymm h hg)
  have hfac:¬(R.lcm id).factorization≤((R\T).lcm id).factorization:=by
    intro h
    exact hnot ((Nat.factorization_le_iff_dvd hL.ne' hG.ne').mp h)
  rw [Finsupp.le_def] at hfac
  push_neg at hfac
  obtain ⟨p,hp⟩:=hfac
  have hprime:p.Prime:=by
    by_contra h
    simp only [Nat.factorization_eq_zero_of_not_prime _ h,Finsupp.zero_apply] at hp
    omega
  let e:=((R\T).lcm id).factorization p+1
  have he:0<e:=by omega
  have hdiv:p^e∣R.lcm id:=(hprime.pow_dvd_iff_le_factorization hL.ne').mpr (by dsimp [e];omega)
  have hnd:¬p^e∣(R\T).lcm id:=by
    intro h
    have hh:=(hprime.pow_dvd_iff_le_factorization hG.ne').mp h
    dsimp [e] at hh
    omega
  refine ⟨p,e,hprime,he,CompactPole.prime_power_lcm_carrier R p e hprime he hR hdiv,?_⟩
  intro n hn hd
  by_contra hnt
  exact hnd (hd.trans (Finset.dvd_lcm (Finset.mem_sdiff.mpr ⟨hn,hnt⟩)))

#print axioms residual_useful_block_contains_carrier
end
end Erdos287
