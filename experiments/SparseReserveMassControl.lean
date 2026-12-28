import SparseSafeReserve
import ThresholdLCMDivisor
import ProtectedMultiplierPower
import FrozenVariableCard
open scoped BigOperators
namespace Erdos287
/-- Any subset of a safe inactive even reserve can be deleted
independently, preserving both geometry and the high congruence. -/
theorem safe_even_reserve_delete (P A T:Finset ℕ) (M B a:ℕ)
    (hB:B≤M) (ha:0<a) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M)
    (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hT:T⊆safeEvenReserve P A a M):
    A\T⊆Finset.Icc a M∧compactGapSafe (A\T) a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A\T,Nat.lcmUpto M/d) := by
  classical
  have hTA:T⊆A:=fun d hd=>(Finset.mem_filter.mp (hT hd)).2.2.2.1
  have hgeo:=compact_gap_safe_independent_toggle a M A T hA hg (fun d hd=>by
    obtain ⟨hmem,ha,hm,hA',hl,hr⟩:=Finset.mem_filter.mp (hT hd)
    exact ⟨ha,hm,hpar d hmem,hl,hr⟩)
  have he:compactToggleSites A T=A\T:=by
    ext d
    simp [compactToggleSites]
    exact fun hd hnot=>False.elim (hnot (hTA hd))
  rw [he] at hgeo
  have htd:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈T,Nat.lcmUpto M/d:=by
    apply Finset.dvd_sum
    intro d hd
    have hmem: d∈P:=(Finset.mem_filter.mp (hT hd)).1
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp (hP hmem)
    exact threshold_lcm_preserved M B d hB ⟨ha.trans_le hlo,hhi⟩ (hsmooth d hmem)
  have hsplit:=Finset.sum_sdiff (f:=fun d=>Nat.lcmUpto M/d) hTA
  have hfin:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A\T,Nat.lcmUpto M/d:=by
    have hh:Nat.lcmUpto M/Nat.lcmUpto B∣(∑ d∈A\T,Nat.lcmUpto M/d)+(∑ d∈T,Nat.lcmUpto M/d):=hsplit.symm ▸ hpass
    exact (Nat.dvd_add_iff_left htd).2 hh
  exact ⟨hgeo.1,hgeo.2,hfin⟩

/-- The dense safe reserve brackets a continuum of possible
high-pass masses, to within a single reciprocal term. -/
theorem sparse_safe_reserve_mass_bracket (P A:Finset ℕ) (M B a:ℕ) (z:ℚ)
    (hB:B≤M) (ha:0<a) (hM:0<M) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hz:z≤∑ d∈A,(1:ℚ)/d)
    (hbudget:(∑ d∈A,(1:ℚ)/d)-z≤((P.card:ℚ)-3*((Finset.Icc a M\A).card:ℚ)-2)/M):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      0≤(∑ d∈S,(1:ℚ)/d)-z ∧ (∑ d∈S,(1:ℚ)/d)-z≤1/(a:ℚ) := by
  classical
  let C:=safeEvenReserve P A a M
  have hcount:=sparse_safe_reserve_count P A a M ha hP hA hg
  have hcountQ:(P.card:ℚ)≤(C.card:ℚ)+3*((Finset.Icc a M\A).card:ℚ)+2:=by exact_mod_cast hcount
  have hmass:(C.card:ℚ)/M≤∑ d∈C,(1:ℚ)/d:=by
    have hh:∑ d∈C,1/(M:ℚ)≤∑ d∈C,(1:ℚ)/d:=by
      apply Finset.sum_le_sum
      intro d hd
      have hmem: d∈P:=(Finset.mem_filter.mp hd).1
      obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp (hP hmem)
      exact one_div_le_one_div_of_le (by exact_mod_cast ha.trans_le hlo) (by exact_mod_cast hhi)
    simpa [div_eq_mul_inv] using hh
  have hM0:0<(M:ℚ):=by exact_mod_cast hM
  have hbudget':(∑ d∈A,(1:ℚ)/d)-z≤∑ d∈C,(1:ℚ)/d:=
    hbudget.trans ((div_le_div_of_nonneg_right (by linarith : (P.card:ℚ)-3*((Finset.Icc a M\A).card:ℚ)-2≤C.card) hM0.le).trans hmass)
  obtain ⟨T,hT,hlo,hhi⟩:=subset_mass_near C (fun d=>(1:ℚ)/d) ((∑ d∈A,(1:ℚ)/d)-z) (1/(a:ℚ)) (by positivity) (by linarith) (fun d hd=>by
    have hmem:d∈P:=(Finset.mem_filter.mp hd).1
    exact ⟨by positivity,one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp (hP hmem)).1)⟩) hbudget'
  have hdel:=safe_even_reserve_delete P A T M B a hB ha hA hg hP hpar hsmooth hpass hT
  have hTA:T⊆A:=fun d hd=>(Finset.mem_filter.mp (hT hd)).2.2.2.1
  have hsplit:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hTA
  exact ⟨A\T,Finset.sdiff_subset,hdel.2.1,hdel.2.2,by linarith,by linarith⟩
#print axioms safe_even_reserve_delete
#print axioms sparse_safe_reserve_mass_bracket
end Erdos287
