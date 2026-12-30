import CompactAdaptedJointGeometry
import CompactDyadicTarget
import CompactSmallPeriodGeometry
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H L V:ℕ} {e:ℕ→ℕ}
theorem small_period_joint_target (F:AdaptedMenuFamily H L V e (anchorSet e)) (B E R M:ℕ) (d:ℕ→ℕ) (z:ℚ)
    (hL:0<L) (h3:3∈oddFamily H) (h5:5∈oddFamily H)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B) (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hB:1000≤B) (hpos:∀ p∈oddFamily H,0<e p) (hpw:∀ p∈oddFamily H,p^(e p)≤B)
    (hper3:12∣e 3+1) (hper5:12∣e 5+1)
    (hperq3:∀ q∈oddFamily H,q-1∣e 3+1) (hperq5:∀ q∈oddFamily H,q-1∣e 5+1)
    (hV:V<E-R+1) (hE:3≤E-R+1) (hEB:2^E≤B) (hEB':B<2^(E+1)) (hEp:0<E) (hR:R≤E)
    (hA8:¬8∣((B+4)/5)) (hB8:¬8∣B)
    (hdy:∀ j,0<j→j≤E-R→(B+4)/5<d j∧d j<B∧2≤d j∧(d j).factorization 2=j ∧
      (∀ q∈oddFamily H,¬q∣d j) ∧ d j∉anchorSet e)
    (hm:bandMass (mandatoryBand ((B+4)/5) B)+2*((((oddFamily H).biUnion F.row∪(Finset.Icc 1 (E-R)).image d)∪dyadicTrim ((B+4)/5) B E R).card:ℚ)/((B+4)/5:ℕ)≤z)
    (hf:z≤bandMass (Finset.Icc ((B+4)/5) B\(((oddFamily H).biUnion F.row∪(Finset.Icc 1 (E-R)).image d)∪dyadicTrim ((B+4)/5) B E R))):
    ∃ S⊆Finset.Icc ((B+4)/5) B, compactGapSafe S ((B+4)/5) B ∧
      (2:ℤ)^E∣∑ x∈S,((evenD B/x:ℕ):ℤ) ∧
      (∀ q∈oddFamily H,(q:ℤ)^(Nat.log q B)∣∑ x∈S,((evenD B/x:ℕ):ℤ)) ∧
      |bandMass S-z|≤(1+(((oddFamily H).biUnion F.row).card:ℚ)+((E-R:ℕ):ℚ))/((B+4)/5:ℕ) := by
  let A:ℕ:=(B+4)/5
  let I:=oddFamily H
  have hlog:∀ p∈I,Nat.log p B=e p:=fun p hp=>Nat.log_eq_of_pow_le_of_lt_pow (hpw p hp) (by have :=hhi p hp;omega)
  have hg:∀ p∈I,∀ x∈F.row p,A<x∧x<B∧(Even x∨(p=3∧x=3^(e 3))∨(p=5∧x=5^(e 5)))∧p∣x∧x.factorization 2≤V∧∀ q∈I,p<q→¬q∣x:=
    fun p hp x hx=>F.row_geometry B p hp hL (hlo p hp) (hhi p hp) hB x hx
  obtain ⟨hO,hY,hdis,hsep⟩:=F.small_period_joint_geometry B E R d hL h3 h5 hlo hhi hB hpos hper3 hper5 hperq3 hperq5 hV hE hdy
  apply dyadic_joint_target A B E R M z I F.row d (by dsimp [A];omega) (by dsimp [A];omega) hEB hEB' hEp hR
    (fun p hp=>⟨(oddFamily_props H p hp).1,(oddFamily_props H p hp).2.1⟩) hO hY
  · intro p hp q hq hn
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hg p hp x hx).2.2.2.2.2 q hq h (hg q hq x hx').2.2.2.1
    · exact (hg q hq x hx').2.2.2.2.2 p hp h (hg p hp x hx).2.2.2.1
  · intro p hp q hq h x hx
    rw [hlog p hp]
    have hh:=hg q hq x hx
    have hp':=(oddFamily_props H p hp).1
    have hcop:Nat.Coprime (p^(e p)) x:=(hp'.coprime_iff_not_dvd.mpr (hh.2.2.2.2.2 p hp h)).pow_left _
    have hdiv:x∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by dsimp [A] at *;omega,hh.2.1.le⟩)
    have hpD:p^(e p)∣evenD B:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by
      have hh:=Nat.pow_le_pow_right hp'.pos (show 1≤e p by have :=hpos p hp;omega)
      rw [pow_one] at hh
      exact hp'.two_le.trans hh,hpw p hp⟩)
    rw [show evenD B=x*(evenD B/x) from (Nat.mul_div_cancel' hdiv).symm] at hpD
    exact_mod_cast hcop.dvd_of_dvd_mul_left hpD
  · intro p hp N
    rw [hlog p hp]
    exact F.row_lift B p hp (hpos p hp) (hpw p hp) (hlo p hp) (hhi p hp) hB N
  · exact hdis
  · intro x hx
    have h:8∣x:=dvd_trans (by rw [←show 2^3=8 by decide];exact pow_dvd_pow _ hE) (Finset.mem_filter.mp hx).2
    have hI:=Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact ⟨lt_of_le_of_ne hI.1 (fun he=>hA8 (by change 8∣A;rw [he];exact h)),lt_of_le_of_ne hI.2 (fun he=>hB8 (he ▸ h))⟩
  · exact hsep
  · exact hm
  · exact hf

#print axioms small_period_joint_target
end Erdos287.FreeLayerLift.AdaptedMenuFamily
