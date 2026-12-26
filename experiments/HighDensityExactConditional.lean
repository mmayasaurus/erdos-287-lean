import HighGridExactBridge
open scoped BigOperators
namespace Erdos287

/-- The limiting precision is explicit: if the uniform approximation
error is strictly below one complementary grid spacing, and the
baseline lies on the target grid, then the sum is exactly the target.
This premise is not implied by fixed-tolerance asymptotics. -/
theorem high_density_exact_if_resolution (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M X:ℕ,0<M→0<X→X≤M→B0≤Nat.log 2 M→M≤X*X→M^11≤X^20→
      ∀ (A A':Finset ℕ) (a:ℕ) (z:ℚ),
      gapSafe A a M→gapSafe A' a M→A⊆Finset.Icc a M→A'⊆Finset.Icc a M→0<a→
      ((∑ n∈A',Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD Nat.lcmUpto M/Nat.lcmUpto X])→
      (∑ n∈A,(1:ℚ)/n)≤z→z≤(∑ n∈A',(1:ℚ)/n)→
      (∃ j:ℤ,(∑ n∈A,(1:ℚ)/n)-z=(j:ℚ)/Nat.lcmUpto X)→
      ((4*M+Q:ℕ):ℚ)/(Q*a)<1/(Nat.lcmUpto X:ℚ)→
      ∃ V⊆Finset.Icc a M,gapSafe V a M ∧ (∑ n∈V,(1:ℚ)/n)=z := by
  obtain ⟨B0,h⟩ := canonical_high_mass_density Q hQ
  refine ⟨B0,?_⟩
  intro M X hM hX hXM hb hsq hpow A A' a z hA hA' hAI hA'I ha hpass hlo hhi hz hres
  obtain ⟨V,hV,hg,hp,he⟩ := h M X hM hX hXM hb hsq hpow A A' a z hA hA' hAI hA'I ha hpass hlo hhi
  have hApos : ∀ n∈A,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hAI hn)).1,(Finset.mem_Icc.mp (hAI hn)).2⟩
  have hVpos : ∀ n∈V,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hV hn)).1,(Finset.mem_Icc.mp (hV hn)).2⟩
  obtain ⟨j,hj⟩ := quotient_lcm_mass_grid A V M X hXM hApos hVpos hp
  obtain ⟨k,hk⟩ := hz
  have hh : (∑ n∈V,(1:ℚ)/n)-z=((j+k:ℤ):ℚ)/Nat.lcmUpto X := by
    rw [Int.cast_add,add_div]
    linarith
  have hC:(0:ℚ)<Nat.lcmUpto X:=by exact_mod_cast Nat.lcmUpto_pos X
  have hlt:=he.trans_lt hres
  rw [hh,abs_div,abs_of_pos hC] at hlt
  have hsmall := (div_lt_div_iff_of_pos_right hC).mp hlt
  have hzero:(j+k:ℤ)=0 := by
    have h1:=abs_lt.mp hsmall
    have h1a : (-1:ℤ)<j+k := by exact_mod_cast h1.1
    have h1b : j+k<(1:ℤ) := by exact_mod_cast h1.2
    omega
  rw [hzero,Int.cast_zero,zero_div] at hh
  exact ⟨V,hV,hg,sub_eq_zero.mp hh⟩
#print axioms high_density_exact_if_resolution
end Erdos287
