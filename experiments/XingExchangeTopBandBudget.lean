import XingExchangeTopBandDensity
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287
/-- Ordinary prime density already gives an unconditional lower
bound for globally frozen even sites in a wide physical interval.
No short-interval distribution result is required. -/
theorem xing_exchange_top_band_frozen_count :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A C:Finset ℕ,
      0<a→3*a≤2*M→3*Y≤M→
      A⊆Finset.Icc a M→C⊆Finset.Icc a M→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      ((∑ n∈A,(1:ℚ)/n)-(∑ n∈C,(1:ℚ)/n)).den∣K→
      ∃ F⊆Finset.Icc a M,(M:ℝ)/12≤(F.card:ℝ)*Real.log M∧
        ∀ n∈F,n∈A↔n∈C := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 15,?_⟩
  intro M hM K Y a A C ha haM hYM hA hC hK hgrid
  obtain ⟨P,hcount,hP⟩:=hB M ((le_max_left _ _).trans hM)
  have hM15:15≤M:=(le_max_right _ _).trans hM
  let F:=P.image fun p=>2*p
  have hF:F⊆Finset.Icc a M:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hu':2*p≤M:=by exact_mod_cast (show 2*(p:ℝ)≤(M:ℝ) by linarith)
    exact Finset.mem_Icc.mpr ⟨by omega,hu'⟩
  refine ⟨F,hF,?_,?_⟩
  · have hc:F.card=P.card:=Finset.card_image_of_injective P (fun x y h=>by omega)
    rw [hc]
    norm_num at hcount
    linarith
  · apply xing_exchange_global_top_band_agree A C (Finset.Icc a M) F M K hA hC
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) _ hgrid
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hp4:4<p:=by omega
    have hpY:Y<p:=by omega
    exact ⟨p,1,hpr,hp4,by decide,by simpa using hl',by simpa using hK p hpr hpY,by simp [dvd_mul_left]⟩

#print axioms xing_exchange_top_band_frozen_count
end Erdos287
