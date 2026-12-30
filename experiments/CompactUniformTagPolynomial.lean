import CompactTrimmedPrimeSupply
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A single fixed-band prime-count threshold suffices for all H and L.
The extra cutoff is explicitly quadratic in the number of forbidden tags. -/
theorem polynomial_large_prime_tags :
    ∃ C:ℕ,∀ H L X:ℕ,C+2*max H 8+160000*(L+1)^2≤X→
      ∃ Q:Finset ℕ,L≤Q.card∧
        ∀ t∈Q,t.Prime∧max H 8<t∧7*t>6*X+12∧9*X<10*t∧t≤X := by
  obtain ⟨B,hB⟩:=Erdos287.eventually_prime_count_band (9/10) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B+100,?_⟩
  intro H L X hX
  obtain ⟨Q,hcard,hQ⟩:=hB X (by omega)
  have hXpos:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
  have hroot:0<Real.sqrt (X:ℝ):=Real.sqrt_pos.2 hXpos
  have hs:Real.sqrt (X:ℝ)^2=X:=Real.sq_sqrt hXpos.le
  have hlog:Real.log (X:ℝ)≤2*Real.sqrt (X:ℝ):=by
    have h:=Real.log_le_sub_one_of_pos hroot
    rw [Real.log_sqrt hXpos.le] at h
    linarith
  have hsq:(400*((L:ℝ)+1))^2≤X:=by
    have h:160000*(L+1)^2≤X:=by omega
    exact_mod_cast (show (400*(L+1))^2≤X by nlinarith only [h])
  have hR:400*((L:ℝ)+1)≤Real.sqrt (X:ℝ):=by
    by_contra! hn
    have :=sq_lt_sq' (show -(400*((L:ℝ)+1))<Real.sqrt (X:ℝ) by linarith) hn
    nlinarith only [this,hs,hsq]
  have hM:100*((L:ℝ)+1)*Real.log (X:ℝ)<X:=by
    have hh:=mul_le_mul_of_nonneg_left hlog (show 0≤100*((L:ℝ)+1) by positivity)
    have hh2:=mul_le_mul_of_nonneg_right hR hroot.le
    nlinarith only [hh,hh2,hs,hroot]
  refine ⟨Q,?_,?_⟩
  · by_contra! hn
    have hn':(Q.card:ℝ)≤L:=by exact_mod_cast (show Q.card≤L by omega)
    have hln:0≤Real.log (X:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
    have hm:=mul_le_mul_of_nonneg_right hn' hln
    norm_num at hcard
    nlinarith only [hcard,hm,hM,hln]
  · intro t ht
    obtain ⟨hp,hl,hu⟩:=hQ t ht
    have hl':9*X<10*t:=by exact_mod_cast (show 9*(X:ℝ)<10*t by linarith)
    have hu':t≤X:=by exact_mod_cast (by simpa using hu : (t:ℝ)≤X)
    exact ⟨hp,by omega,by omega,hl',hu'⟩
#print axioms polynomial_large_prime_tags
end Erdos287.FreeLayerLift
