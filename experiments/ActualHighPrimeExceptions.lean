import ReciprocalNumeratorEntropy
import UniformCofactorRow
open scoped BigOperators
namespace Erdos287

/-- If a high prime p has any selected multiple, the corresponding
    positive cleared numerator is among the distinct cofactor sums.
    This connects the exception set to the original list, not merely
    to an assumed modular problem. -/
theorem retained_high_prime_exception (xs : List ℕ) (M K A p : ℕ)
    (P : Finset ℕ) (hpP : p∈P) (hP : p.Prime) (hg : smallGaps xs)
    (hpos : ∀ d∈xs,0<d)
    (hhi : ∀ d∈xs,d≤M)
    (hcut : M<p*(K+1))
    (he : numer xs=denom xs)
    (hA : 0<A) (hdiv : ∀ c∈Finset.Icc 1 K,c∣A)
    (hsel : ∃ d∈xs,p∣d) :
    p∈possibleBadPrimes P (numeratorValues (Finset.Icc 1 K) A) := by
  classical
  let cs := quotientRow xs p
  let S := cs.toFinset
  have hmem : ∀ c∈cs,1≤c ∧ c≤K := by
    intro c hc
    have hpc := (quotientRow_mem xs p c hP.pos).mp hc
    have hp0 := hpos _ hpc
    have hpM := hhi _ hpc
    constructor
    · by_contra! hz
      have hc0:c=0 := by omega
      simp [hc0] at hp0
    · by_contra! hz
      have hh := Nat.mul_le_mul_left p (show K+1≤c by omega)
      omega
  have hS : S⊆Finset.Icc 1 K := by
    intro c hc
    exact Finset.mem_Icc.mpr (hmem c (List.mem_toFinset.mp hc))
  have hprime : ∀ r,r∣p → 1<r → r<p → False := by
    intro r hr h1 h2
    rcases (Nat.dvd_prime hP).mp hr with h|h <;> omega
  have hC : p∣(cs.map (fun c=>A/c)).sum := by
    have h := top_layer_congruence p 0 A xs hP.one_lt hprime hpos he (by
      intro d hd hdp
      have hdp' : p∣d := by simpa using hdp
      have hc : d/p∈cs := by
        apply (quotientRow_mem xs p (d/p) hP.pos).mpr
        rwa [Nat.mul_div_cancel' hdp']
      simpa using hdiv (d/p) (Finset.mem_Icc.mpr (hmem _ hc)))
    simpa [cs,quotientRow,List.map_map,Function.comp_def] using h
  have hnodup := (quotientRow_ordered xs p hP.pos hg).nodup
  have hsum : ∑ c∈S,A/c=(cs.map (fun c=>A/c)).sum := List.sum_toFinset _ hnodup
  let N := ∑ c∈S,A/c
  have hN : N∈numeratorValues (Finset.Icc 1 K) A :=
    Finset.mem_image.mpr ⟨S,Finset.mem_powerset.mpr hS,rfl⟩
  obtain ⟨d,hd,hpdiv⟩ := hsel
  have hcS : d/p∈S := by
    apply List.mem_toFinset.mpr
    apply (quotientRow_mem xs p (d/p) hP.pos).mpr
    rwa [Nat.mul_div_cancel' hpdiv]
  have hpositive : 0<N := by
    apply Finset.sum_pos'
    · intro c hc
      exact Nat.zero_le _
    · refine ⟨d/p,hcS,?_⟩
      have hcd := hdiv _ (hS hcS)
      have hc0 := (Finset.mem_Icc.mp (hS hcS)).1
      exact Nat.div_pos (Nat.le_of_dvd hA hcd) (by omega)
  exact Finset.mem_filter.mpr ⟨hpP,N,hN,hpositive,by simpa [N,hsum] using hC⟩

#print axioms retained_high_prime_exception
end Erdos287
