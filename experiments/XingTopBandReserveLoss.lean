import XingTopBandReserveMassCap
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A pool containing many frozen sites loses at least one reciprocal
unit 1/M per frozen site, without needing to enumerate the rest. -/
theorem xing_top_band_reserve_loss (A T U P F:Finset ℕ) (M K:ℕ)
    (hM:0<M) (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P)
    (hF:F⊆P) (hP:P⊆U) (hU:∀ n∈U,0<n∧n≤M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n)
    (hgrid:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+(F.card:ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  have h:=xing_top_band_reserve_mass_cap A T U P F M K hA hT hd hpool hU hFactor hgrid
  have hf:(F.card:ℚ)/M≤∑ n∈F,(1:ℚ)/n:=by
    calc
      _=∑ n∈F,(1:ℚ)/M:=by simp [div_eq_mul_inv]
      _≤_:=Finset.sum_le_sum (fun n hn=>by
        have hh:=hU n (hP (hF hn))
        have h0:(0:ℚ)<n:=by exact_mod_cast hh.1
        have h1:(n:ℚ)≤M:=by exact_mod_cast hh.2
        exact one_div_le_one_div_of_le h0 h1)
  have hs:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hF
  linarith
#print axioms xing_top_band_reserve_loss
end
end Erdos287
