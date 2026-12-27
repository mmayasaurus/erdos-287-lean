import ParityAverageMass
open scoped BigOperators
namespace Erdos287

/-- If a compatible frozen assignment leaves room on both sides
of the target under the explicit mass margins, all corresponding
row constraints survive a convex interpolation to the target.
This is not an exact integral selection theorem. -/
theorem parity_average_fractional_target (S F:Finset ℕ) (a M:ℕ) (T:ℚ)
    (ha:1<a) (hab:a≤M) (hS:S⊆Finset.Icc a M) (hSF:Disjoint S F)
    (hF:∀ n∈F,a<n∧n<M) (hsep:∀ n∈F,n+1∉F)
    (hlo:(gridMass (Finset.Icc a M)+gridMass (S∪F))/2+
        (1/(a:ℚ)+1/(M:ℚ)+(F.card:ℚ)/((a:ℚ)*((a:ℚ)-1)))/2≤T)
    (hhi:T≤gridMass (Finset.Icc a M)-gridMass F):
    ∃ X Y:Finset ℕ, ∃ r:ℚ, 0≤r∧r≤1∧
      gapSafe X a M∧gapSafe Y a M∧S⊆X∧S⊆Y∧
      X⊆Finset.Icc a M\F∧Y⊆Finset.Icc a M\F∧
      (1-r)*gridMass X+r*gridMass Y=T:=by
  obtain ⟨X,hg,hSX,hX,hm⟩:=parity_average_mass_bracket S F a M ha hab hS hSF hF hsep
  let Y:=Finset.Icc a M\F
  have hY:gapSafe Y a M:=by
    refine ⟨hX hg.1,hX hg.2.1,?_⟩
    intro n hn hm
    exact (hg.2.2 n hn hm).imp (fun h=>hX h) (fun h=>hX h)
  have hYS:S⊆Y:=hSX.trans hX
  have hFsub:F⊆Finset.Icc a M:=fun n hn=>Finset.mem_Icc.mpr ⟨(hF n hn).1.le,(hF n hn).2.le⟩
  have hdiff:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hFsub
  change gridMass Y+gridMass F=gridMass (Finset.Icc a M) at hdiff
  have hx:gridMass X≤T:=hm.trans hlo
  have hy:T≤gridMass Y:=by linarith
  by_cases h:gridMass X=gridMass Y
  · exact ⟨X,Y,0,by norm_num,by norm_num,hg,hY,hSX,hYS,hX,by rfl,by simp;linarith⟩
  have hpos:0<gridMass Y-gridMass X:=by
    rcases lt_or_gt_of_ne h with h|h <;> linarith
  let r:ℚ:=(T-gridMass X)/(gridMass Y-gridMass X)
  have hr0:0≤r:=div_nonneg (by linarith) hpos.le
  have hr1:r≤1:=(div_le_iff₀ hpos).mpr (by linarith)
  refine ⟨X,Y,r,hr0,hr1,hg,hY,hSX,hYS,hX,by rfl,?_⟩
  dsimp [r]
  field_simp [show gridMass Y-gridMass X≠0 by linarith]
  ring
#print axioms parity_average_fractional_target
end Erdos287
