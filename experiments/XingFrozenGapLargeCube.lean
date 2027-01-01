import XingFrozenGapCube
import AnchorQuantitativePrimeBand
open scoped BigOperators
namespace Erdos287
/-- Prime density supplies a large gap-safe cube with mutually distinct
congruence classes modulo any sufficiently smooth grid. Its endpoints
are fixed; all of its choices are actual denominator sets. -/
theorem xing_frozen_gap_large_cube :
    ∃ B:ℕ,∀ M≥B,∀ a K Y:ℕ,
      0<a→3*a≤2*M→3*Y≤M→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      ∃ F D:Finset ℕ,F⊆Finset.Icc a M ∧ D⊆Finset.Icc a M ∧ Disjoint D F ∧
        (M:ℝ)/24≤(F.card:ℝ)*Real.log M ∧
        (∀ S⊆F,gapSafe (D∪S) a M) ∧
        (∀ S⊆F,∀ T⊆F,S≠T→
          ¬((∑ n∈D∪S,(1:ℚ)/n)-(∑ n∈D∪T,(1:ℚ)/n)).den∣K) := by
  classical
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/3) (5/12) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 15,?_⟩
  intro M hM a K Y ha haM hYM hk
  obtain ⟨P,hcount,hP⟩:=hB M ((le_max_left _ _).trans hM)
  have hM15:15≤M:=(le_max_right _ _).trans hM
  let F:=P.image fun p=>2*p
  have hF:∀ n∈F,a<n∧n<M∧n%2=0:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hu':12*p≤5*M:=by exact_mod_cast (show 12*(p:ℝ)≤5*(M:ℝ) by linarith)
    omega
  have hf2:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<3*p:=by exact_mod_cast (show (M:ℝ)<3*(p:ℝ) by linarith)
    have hp4:4<p:=by omega
    have hpY:Y<p:=by omega
    exact ⟨p,1,hpr,hp4,by decide,by simpa using hl',by simpa using hk p hpr hpY,by simp [dvd_mul_left]⟩
  obtain ⟨D,hD,hd,hg,hsep⟩:=xing_frozen_gap_cube a M K F ha (by omega) hF hf2
  refine ⟨F,D,?_,hD,hd,?_,hg,hsep⟩
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨(hF n hn).1.le,(hF n hn).2.1.le⟩
  · have hc:F.card=P.card:=Finset.card_image_of_injective P (fun x y h=>by omega)
    rw [hc]
    norm_num at hcount
    linarith
#print axioms xing_frozen_gap_large_cube
end Erdos287
