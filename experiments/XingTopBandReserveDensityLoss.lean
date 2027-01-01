import XingTopBandReserveLoss
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If an unfiltered pool contains the even prime-double band, the
available exact monotone correction must lose at least order 1/log M
in mass. This needs no short-interval prime distribution estimate. -/
theorem xing_top_band_reserve_density_loss :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A T P:Finset ℕ,
      0<a→3*a≤2*M→3*Y≤M→
      A⊆Finset.Icc a M→T⊆Finset.Icc a M→P⊆Finset.Icc a M→Disjoint A T→T⊆P→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ p:ℕ,p.Prime→M<3*p→2*p≤M→2*p∈P)→
      (-(∑ n∈T,(1:ℚ)/n)).den∣K→
      ∃ F⊆P,(M:ℝ)/12≤(F.card:ℝ)*Real.log M∧
        (∑ n∈T,(1:ℚ)/n)+(F.card:ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/3) (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 15,?_⟩
  intro M hM K Y a A T P ha haM hYM hA hT hP hd hpool hK hband hg
  obtain ⟨Q,hcount,hQ⟩:=hB M ((le_max_left _ _).trans hM)
  have hM15:15≤M:=(le_max_right _ _).trans hM
  let F:=Q.image fun p=>2*p
  have hF:F⊆P:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hQ p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hu':2*p≤M:=by exact_mod_cast (show 2*(p:ℝ)≤(M:ℝ) by linarith)
    exact hband p hpr hl' hu'
  refine ⟨F,hF,?_,?_⟩
  · have hc:F.card=Q.card:=Finset.card_image_of_injective Q (fun x y h=>by omega)
    rw [hc]
    norm_num at hcount
    linarith
  · apply xing_top_band_reserve_loss A T (Finset.Icc a M) P F M K (by omega) hA hT hd hpool hF hP
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) _ hg
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hQ p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hp4:4<p:=by omega
    have hpY:Y<p:=by omega
    exact ⟨p,1,hpr,hp4,by decide,by simpa using hl',by simpa using hK p hpr hpY,by simp [dvd_mul_left]⟩
#print axioms xing_top_band_reserve_density_loss
end
end Erdos287
