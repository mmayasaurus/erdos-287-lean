import CompactAllPrimeTrimQuadratic
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Strictly approximate one on either side while clearing all powers
of the chosen primes, with no prescribed starting configuration. -/
theorem finite_prime_one_sided (I:Finset ℕ) (H:ℕ) (hH:3≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    ∃ C:ℕ,∀ N:ℕ,∀ upper:Bool,
      ∃ B>N,B≤C*(N+1)^2 ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈I,(p:ℤ)^Nat.log p B∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
        |bandMass S-1|≤1/((N:ℚ)+1) ∧
        (if upper then 1<bandMass S else bandMass S<1) := by
  obtain ⟨D,hD⟩:=all_prime_trim_quadratic I H hH hP
  refine ⟨D*10000,?_⟩
  intro N upper
  let m:=100*(N+1)
  let eps:ℚ:=1/(m:ℚ)
  let z:ℚ:=if upper then 1+2*eps else 1-2*eps
  have hm:(100:ℚ)≤m:=by exact_mod_cast (show 100≤m by dsimp [m];omega)
  have hmp:(0:ℚ)<m:=by linarith
  have heps:0<eps:=by dsimp [eps];positivity
  have hsmall:eps≤1/100:=by
    dsimp [eps];apply (div_le_div_iff₀ hmp (by norm_num)).2;linarith
  have hz:49/50≤z∧z≤6/5:=by
    cases upper <;> simp [z] <;> constructor <;> linarith
  obtain ⟨B,hB,hup,S,hS,hg,hmod,herr⟩:=hD (m-1) z hz
  have hme:m-1+1=m:=by
    have hmpos:0<m:=by dsimp [m];omega
    omega
  have hN:N≤m-1:=by dsimp [m];omega
  have hbound:B≤D*10000*(N+1)^2:=by
    rw [hme] at hup
    calc
      B≤D*m^2:=hup
      _=D*10000*(N+1)^2:=by dsimp [m];ring
  have herr':|bandMass S-z|≤eps:=by
    have hmQ:(↑(m-1):ℚ)+1=m:=by exact_mod_cast hme
    simpa [eps,hmQ] using herr
  have habs:=abs_le.mp herr'
  have h3:3*eps≤1/((N:ℚ)+1):=by
    dsimp [eps,m]
    push_cast
    have hpos:(0:ℚ)<(N:ℚ)+1:=by positivity
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) hpos).2
    linarith
  refine ⟨B,lt_of_le_of_lt hN hB,hbound,S,hS,hg,hmod,abs_le.mpr ?_,?_⟩
  · cases upper <;> simp [z] at habs <;> constructor <;> linarith
  · cases upper <;> simp [z] at habs ⊢ <;> linarith
#print axioms finite_prime_one_sided
end Erdos287.FreeLayerLift
