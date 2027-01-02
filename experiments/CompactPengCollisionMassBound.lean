import CompactPengRootDensityFactorSum
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_prime_density_nonneg {k:ℕ} (W:ℕ) (d f:Fin k→ℕ):
    0≤compactPrimeDensity W d f:=by
  unfold compactPrimeDensity
  split_ifs <;> positivity

/-- A collision in the additional sieve root has a prime witness. -/
theorem compact_root_collision_prime {k:ℕ} (q:ℕ) (hq:q≠0) (j:Fin k) (d f:Fin k→ℕ):
    (∃ l,l≠j∧¬q.Coprime (Nat.lcm (d l) (f l)))↔
      ∃ p∈q.primeFactors,∃ l,l≠j∧p∣Nat.lcm (d l) (f l) :=by
  constructor
  · rintro ⟨l,hl,H⟩
    by_contra! h
    apply H
    apply Nat.coprime_of_dvd'
    intro p hp hpq hpL
    exact False.elim (h p (Nat.mem_primeFactors.mpr ⟨hp,hpq,hq⟩) l hl hpL)
  · rintro ⟨p,hp,l,hl,hpl⟩
    refine ⟨l,hl,?_⟩
    intro H
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (H.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpl)

theorem compact_collision_indicator_bound {k:ℕ} (q:ℕ) (hq:q≠0) (j:Fin k) (d f:Fin k→ℕ) (v:ℝ) (hv:0≤v):
    (if ∃ l,l≠j∧¬q.Coprime (Nat.lcm (d l) (f l)) then v else 0)≤
      ∑ p∈q.primeFactors,∑ l:Fin k,if l≠j∧p∣Nat.lcm (d l) (f l) then v else 0:=by
  classical
  split_ifs with H
  · obtain ⟨p,hp,l,hl,hpl⟩:=(compact_root_collision_prime q hq j d f).mp H
    have h1:v≤∑ l':Fin k,if l'≠j∧p∣Nat.lcm (d l') (f l') then v else 0:=by
      have H:=Finset.single_le_sum (f:=fun l':Fin k=>if l'≠j∧p∣Nat.lcm (d l') (f l') then v else 0)
        (s:=univ) (fun a _=>by split_ifs <;> positivity) (mem_univ l)
      simpa [hl,hpl] using H
    exact h1.trans (Finset.single_le_sum (f:=fun p':ℕ=>∑ l:Fin k,if l≠j∧p'∣Nat.lcm (d l) (f l) then v else 0) (fun p' _=>Finset.sum_nonneg (fun a _=>by split_ifs <;> positivity)) hp)
  · exact Finset.sum_nonneg (fun p _=>Finset.sum_nonneg (fun a _=>by split_ifs <;> positivity))

/-- The absolute density discrepancy is bounded by the sum of single
prime, single coordinate absolute coefficient masses, divided by φ(q). -/
theorem compact_collision_mass_bound {k:ℕ} (q W:ℕ) (hq:q≠0) (j:Fin k) (lam:(Fin k→ℕ)→₀ℝ):
    |∑ d∈lam.support,∑ f∈lam.support,if ∃ l,l≠j∧¬q.Coprime (Nat.lcm (d l) (f l))
      then lam d*lam f*compactPrimeDensity W d f else 0|≤
      ∑ d∈lam.support,∑ f∈lam.support,∑ p∈q.primeFactors,∑ l:Fin k,
        if l≠j∧p∣Nat.lcm (d l) (f l) then |lam d*lam f*compactPrimeDensity W d f| else 0:=by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro f hf
  have H:=compact_collision_indicator_bound q hq j d f |lam d*lam f*compactPrimeDensity W d f| (abs_nonneg _)
  simpa only [apply_ite abs,abs_zero] using H
#print axioms compact_root_collision_prime
#print axioms compact_collision_mass_bound
end
end Erdos287.CompactPole
