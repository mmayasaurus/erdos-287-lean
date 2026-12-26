import TerminalIntervalExceptions
open scoped BigOperators
namespace Erdos287

/-- The entropy of a terminal cofactor pool can be split into a
common smooth grid and the actual remaining exceptional sites.
No full [1,K] pool is required. -/
theorem common_pool_entropy_exception (J V P:Finset ℕ) (D D₀ L B C:ℕ)
    (hD:0<D) (hD₀:0<D₀)
    (hJ:∀ c∈J,0<c ∧ c∣D)
    (hV:∀ c∈J∩V,0<c ∧ c∣D₀)
    (hB:∑ c∈J∩V,D₀/c≤B)
    (hP:∀ p∈P,p.Prime ∧ L≤p)
    (hsize:∑ c∈J,D/c<L^(C+1)) :
    (possibleBadPrimes P (numeratorValues J D)).card≤(((B+1)*2^(J\V).card)-1)*C := by
  have he:=common_pool_exception_budget J P D L C hD hJ hP hsize
  have hcard:=reciprocal_entropy_split J V D₀ B hD₀ hV hB
  exact he.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcard 1))

/-- A terminal interval of cofactors [u,v] has at most 2^(v+1-u)
distinct numerator choices: this count recognizes its actual
shorter length and can be combined with stronger entropy bounds. -/
theorem terminal_interval_entropy (u v:ℕ) :
    (subsetValues (Finset.Icc u v) (fun n=>(1:ℚ)/n)).card≤2^(v+1-u) := by
  classical
  unfold subsetValues
  exact Finset.card_image_le.trans (by rw [Finset.card_powerset,Nat.card_Icc])

/-- Uniform endpoint geometry: for primes in [L,U], all actual
cofactors lie in one common interval from ceil(a/U) to floor(M/L).
This is the controlled-pool assumption required by the exception
count and avoids enumerating a prime-specific family. -/
theorem common_endpoint_cofactors (A:Finset ℕ) (a M p L U:ℕ)
    (hp:0<p) (hL:0<L) (hLp:L≤p) (hpU:p≤U)
    (hA:∀ n∈A,a≤n ∧ n≤M) :
    ordinaryRowCofactors A p⊆Finset.Icc ((a+U-1)/U) (M/L) := by
  intro c hc
  have hmem: p*c∈A:=(ordinary_row_image_mem A p c hp).mp hc
  obtain ⟨ha,hM⟩:=hA _ hmem
  have hU:0<U:=hp.trans_le hpU
  have h1:a≤U*c:=ha.trans (Nat.mul_le_mul_right c hpU)
  have h2:L*c≤M:=(Nat.mul_le_mul_right c hLp).trans hM
  refine Finset.mem_Icc.mpr ⟨?_,?_⟩
  · apply (Nat.div_le_iff_le_mul_add_pred hU).2
    omega
  · exact (Nat.le_div_iff_mul_le hL).2 (by simpa [Nat.mul_comm] using h2)
#print axioms common_pool_entropy_exception
#print axioms terminal_interval_entropy
#print axioms common_endpoint_cofactors
end Erdos287
