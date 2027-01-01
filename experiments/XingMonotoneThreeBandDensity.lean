import XingMonotoneFixedCofactorDensity
open scoped BigOperators
namespace Erdos287
/-- A prime band between M/4 and M/3 supplies frozen triples.
The physical pool contains those multiples and the cutoff misses
their primes. -/
theorem xing_monotone_triple_band_density :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P:Finset ℕ,
      0<a→4*a≤3*M→4*Y≤M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→M<4*p→3*p≤M→3*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ((∑ n∈T,(1:ℚ)/n):ℝ)+1/(24*Real.log M)≤((∑ n∈P,(1:ℚ)/n):ℝ) := by
  obtain ⟨B,hB⟩:=xing_monotone_fixed_cofactor_density 3 4 (1/4) (1/3) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B,?_⟩
  intro M hM K Y a A T P ha hageo hY hA hT hP hd hpool hK hband hg
  have ha':(a:ℝ)≤(3:ℕ)*(1/4:ℝ)*M:=by
    have hh:4*(a:ℝ)≤3*(M:ℝ):=by exact_mod_cast hageo
    norm_num
    linarith
  have hY':(Y:ℝ)≤(1/4:ℝ)*M:=by
    have hh:4*(Y:ℝ)≤M:=by exact_mod_cast hY
    linarith
  have hband':∀ p:ℕ,p.Prime→(1/4:ℝ)*M<p→(p:ℝ)≤(1/3:ℝ)*M→3*p∈P:=by
    intro p hp hl hu
    have hl':M<4*p:=by exact_mod_cast (show (M:ℝ)<4*(p:ℝ) by linarith)
    have hu':3*p≤M:=by exact_mod_cast (show 3*(p:ℝ)≤(M:ℝ) by linarith)
    exact hband p hp hl' hu'
  have h:=hB M hM K Y a A T P ha ha' hY' hA hT hP hd hpool hK hband' hg
  have heq:((1/3:ℝ)-1/4)/(2*Real.log M)=1/(24*Real.log M):=by ring
  rwa [heq] at h
#print axioms xing_monotone_triple_band_density
end Erdos287
