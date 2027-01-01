import XingMonotoneThreeBandDensity
import XingTopBandDensityRealLoss
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The double and triple bands may be charged separately because
their products cannot coincide when the primes exceed 3. This gives
a larger loss than either band alone. -/
theorem xing_double_triple_combined (A T U P Q R:Finset ℕ) (M K H:ℕ)
    (hA:A⊆U) (hT:T⊆U) (hd:Disjoint A T) (hpool:T⊆P) (hP:P⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hQ:∀ p∈Q,p.Prime∧3<p∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧2*p∈P)
    (hR:∀ p∈R,p.Prime∧3<p∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧3*p∈P)
    (hg:(-(∑ n∈T,(1:ℚ)/n)).den∣K):
    (∑ n∈T,(1:ℚ)/n)+((Q.card+R.card:ℕ):ℚ)/M≤∑ n∈P,(1:ℚ)/n := by
  let X:=Q.image fun p=>2*p
  let Y:=R.image fun p=>3*p
  let F:=X∪Y
  have hXY:Disjoint X Y:=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hm
    have hpr: p.Prime:=(hQ p hp).1
    have hdiv:p∣3*q:=by rw [he];exact dvd_mul_left _ _
    have hp3:¬p∣3:=fun h=>(not_le_of_gt (hQ p hp).2.1) (Nat.le_of_dvd (by decide) h)
    have hpq:p∣q:=(hpr.dvd_mul.mp hdiv).resolve_left hp3
    have heq:p=q:=((hR q hq).1.eq_one_or_self_of_dvd _ hpq).resolve_left hpr.ne_one
    subst q
    have hp0:p>0:=hpr.pos
    omega
  have hc:F.card=Q.card+R.card:=by
    dsimp [F]
    rw [Finset.card_union_of_disjoint hXY]
    congr 1
    · exact Finset.card_image_of_injective Q (fun x y h=>by omega)
    · exact Finset.card_image_of_injective R (fun x y h=>by omega)
  have hF:F⊆P:=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
      exact (hQ p hp).2.2.2.2.2.2
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
      exact (hR p hp).2.2.2.2.2.2
  have hrows:∀ n∈F,∃ p∈Q∪R,p^1∣n:=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
      exact ⟨p,Finset.mem_union_left _ hp,by simp⟩
    · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
      exact ⟨p,Finset.mem_union_right _ hp,by simp⟩
  have hq:∀ p∈Q∪R,p.Prime∧¬p∣K∧M/p≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ):=by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨h1,_,h2,h3,h4,h5,_⟩:=hQ p hp
      exact ⟨h1,h2,h3,h4,h5⟩
    · obtain ⟨h1,_,h2,h3,h4,h5,_⟩:=hR p hp
      exact ⟨h1,h2,h3,h4,h5⟩
  have h:=xing_monotone_multiband_loss A T U P (Q∪R) F M K id (fun _=>1) (fun _=>H)
    hA hT hd hpool hF hP hU (fun p hp=>by simpa using hq p hp) hrows hg
  rw [hc] at h
  exact h
#print axioms xing_double_triple_combined
end
end Erdos287
