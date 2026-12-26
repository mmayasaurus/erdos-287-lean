import ProtectedCanonicalHighDensity
import ReserveFreezeBridge
import HighGridExactBridge
open scoped BigOperators
namespace Erdos287

/-- Conditional exact lifting: a common clear reserve with a full
attainable interval corrects the fixed-tolerance interpolation.
No approximation to a single exponentially fine lattice point is
needed. The reserve and bracket existence are explicit hypotheses. -/
theorem protected_high_reserve_correction (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M X:ℕ,0<M→0<X→X≤M→B0≤Nat.log 2 M→M≤X*X→M^11≤X^20→
      ∀ (A A' C:Finset ℕ) (a r u v:ℕ) (z m:ℚ),
      gapSafe A a M→gapSafe A' a M→A⊆Finset.Icc a M→A'⊆Finset.Icc a M→0<a→
      ((∑ n∈A',Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD Nat.lcmUpto M/Nat.lcmUpto X])→
      (∑ n∈A,(1:ℚ)/n)≤m→m≤(∑ n∈A',(1:ℚ)/n)→
      (∀ i∈C,ClearSite A a M i ∧ ClearSite A' a M i ∧ i%2=r ∧ 0 < i ∧ (i ∣ Nat.lcmUpto X))→
      attainsInterval C (fun i=>Nat.lcmUpto X/i) u v→
      (∃ j:ℤ,(∑ n∈A,(1:ℚ)/n)-z=(j:ℚ)/Nat.lcmUpto X)→
      (u:ℚ)/Nat.lcmUpto X+((4*M+Q:ℕ):ℚ)/(Q*a)≤m-z→
      m-z≤(v:ℚ)/Nat.lcmUpto X-((4*M+Q:ℕ):ℚ)/(Q*a)→
      ∃ V⊆Finset.Icc a M,gapSafe V a M ∧ (∑ n∈V,(1:ℚ)/n)=z := by
  obtain ⟨B0,h⟩ := protected_canonical_high_density Q hQ
  refine ⟨B0,?_⟩
  intro M X hM hX hXM hb hsq hpow A A' C a r u v z m hA hA' hAI hA'I ha hpass hlo hhi hC hint hgrid hml hmh
  obtain ⟨S,hS,hkeep,hg,hp,he⟩ := h M X hM hX hXM hb hsq hpow A A' a m hA hA' hAI hA'I ha hpass hlo hhi
  have hApos : ∀ n∈A,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hAI hn)).1,(Finset.mem_Icc.mp (hAI hn)).2⟩
  have hSpos : ∀ n∈S,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hS hn)).1,(Finset.mem_Icc.mp (hS hn)).2⟩
  obtain ⟨j,hj⟩:=quotient_lcm_mass_grid A S M X hXM hApos hSpos hp
  obtain ⟨k,hk⟩:=hgrid
  have hgrid' : ∃ j:ℤ,(∑ n∈S,(1:ℚ)/n)-z=(j:ℚ)/Nat.lcmUpto X := by
    refine ⟨j+k,?_⟩
    rw [Int.cast_add,add_div]
    linarith
  have hC' : ∀ i∈C,ClearSite S a M i ∧ i%2=r ∧ 0 < i ∧ (i ∣ Nat.lcmUpto X) := by
    intro i hi
    obtain ⟨hca,hcb,hrest⟩:=hC i hi
    have hkeep' : ∀ n,n∈A→n∈A'→n∈S := fun n h1 h2=>hkeep (Finset.mem_inter.mpr ⟨h1,h2⟩)
    exact ⟨⟨hca.1,hca.2.1,hkeep' _ hca.2.2.1 hcb.2.2.1,
      hkeep' _ hca.2.2.2.1 hcb.2.2.2.1,hkeep' _ hca.2.2.2.2 hcb.2.2.2.2⟩,hrest⟩
  obtain ⟨V,hV,hvg,hvm⟩ := interpolation_reserve_bridge S C a M (Nat.lcmUpto X) r u v z m
    (((4*M+Q:ℕ):ℚ)/(Q*a)) (Nat.lcmUpto_pos X) hg hC' hint he hgrid' hml hmh
  exact ⟨V,hV.trans hS,hvg,hvm⟩
#print axioms protected_high_reserve_correction
end Erdos287
