import CompactFinalMassMargin
import CompactFinalTargetMargin
import CompactSmallPeriodTarget
import CompactAnchorValuationCap
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open AdaptedMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem finite_joint_small_period_trim {H L V B E R N:ℕ} {e:ℕ→ℕ}
    (F:AdaptedMenuFamily H L V e (anchorSet e)) (d:ℕ→ℕ) (M:ℕ) (z:ℚ) (hz:49/50≤z∧z≤6/5)
    (hL:0<L) (h3:3∈oddFamily H) (h5:5∈oddFamily H)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B) (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hB:1000≤B) (hpos:∀ p∈oddFamily H,0<e p) (hpw:∀ p∈oddFamily H,p^(e p)≤B)
    (hper3:12∣e 3+1) (hper5:12∣e 5+1)
    (hperq3:∀ q∈oddFamily H,q-1∣e 3+1) (hperq5:∀ q∈oddFamily H,q-1∣e 5+1)
    (hEV:V<E-R+1) (hE3:3≤E-R+1) (hEB:2^E≤B) (hEB':B<2^(E+1)) (hEp:4≤E) (hR:R≤E)
    (hA8:¬8∣((B+4)/5)) (hB8:¬8∣B) (h20:20∣B)
    (hdy:∀ j,0<j→j≤E-R→(B+4)/5<d j∧d j<B∧2≤d j∧(d j).factorization 2=j ∧
      (∀ q∈oddFamily H,¬q∣d j)∧d j∉anchorSet e)
    (hFB:((F.cap*(oddFamily H).card+1)*(10000*(N+1)))^2≤B)
    (hQsq:(10000*(N+1))^2≤B) (hZB:(dyadicTrim ((B+4)/5) B E R).card*(10000*(N+1))≤B):
    ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (2:ℤ)^E∣∑ x∈S,((evenD B/x:ℕ):ℤ) ∧
      (∀ q∈oddFamily H,(q:ℤ)^(Nat.log q B)∣∑ x∈S,((evenD B/x:ℕ):ℤ)) ∧
      |bandMass S-z|≤(1:ℚ)/(N+1) := by
  let I:=oddFamily H
  let Q:=10000*(N+1)
  let A:ℕ:=(B+4)/5
  let O:=I.biUnion F.row
  let Y:Finset ℕ:=(Finset.Icc 1 (E-R)).image d
  let Z:=dyadicTrim A B E R
  let U:=O∪Y∪Z
  have hO:O.card*Q≤B:=F.adapted_pool_budget B Q hFB hpw
  have hEY:E*Q≤B:=dyadic_budget E B Q (by omega) hEB hQsq
  have hY:Y.card≤E-R:=Finset.card_image_le.trans (by simp [Nat.card_Icc])
  have hZQ:Z.card*Q≤B:=hZB
  have hUcard:U.card≤O.card+Y.card+Z.card:=(Finset.card_union_le _ _).trans (by have :=Finset.card_union_le O Y;omega)
  have hU:U.card*Q≤3*B:=by
    have hh:=Nat.mul_le_mul_right Q hUcard
    have hYQ: Y.card*Q≤B:=(Nat.mul_le_mul_right Q (show Y.card≤E by omega)).trans hEY
    rw [Nat.add_mul,Nat.add_mul] at hh
    exact hh.trans (by omega)
  have hUF:U⊆Finset.Icc A B:=by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
        have hg:=F.row_geometry B p hp hL (hlo p hp) (hhi p hp) hB x hx
        exact Finset.mem_Icc.mpr ⟨hg.1.le,hg.2.1.le⟩
      · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
        have hh:=Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨(hdy j (by omega) hh.2).1.le,(hdy j (by omega) hh.2).2.1.le⟩
    · exact (Finset.mem_filter.mp hx).1
  obtain ⟨hm,hf⟩:=final_target_margins B Q U z hz hB h20 (by dsimp [Q];omega) hU hUF
  obtain ⟨S,hS,hg,h2,hodd,herr⟩:=F.small_period_joint_target B E R M d z hL h3 h5 hlo hhi hB hpos hpw
    hper3 hper5 hperq3 hperq5 hEV hE3 hEB hEB' (by omega) hR hA8 hB8 hdy hm hf
  refine ⟨S,hS,hg,h2,hodd,herr.trans ?_⟩
  exact final_error_bound B N O.card E R hB h20 hO hEY (by
    have hQ:0<Q:=by dsimp [Q];omega
    have hh:Q≤Q^2:=by nlinarith only [hQ]
    exact hh.trans hQsq)
#print axioms finite_joint_small_period_trim
end Erdos287.FreeLayerLift
