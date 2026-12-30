import CompactFiniteActualTrim
import CompactAdaptedRowwiseSupply
import CompactDyadicFivePrime
import CompactLogstepAlign
import CompactZeroJointTrim
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open AdaptedMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sum_five_bounds_trim (a b c d f g B:ℕ) (h:a+b+c+d+f+g<B):
    a≤B ∧ b≤B ∧ c≤B ∧ d≤B ∧ f<B ∧ g≤B := by omega

/-- The two absolute supply thresholds are independent of H,N,z. -/
theorem all_finite_prime_target_mass_logstep :
    ∃ A₀ D₀ D:ℕ,∀ H N:ℕ,∀ z:ℚ,49/50≤z∧z≤6/5→
      let H':=max H 5
      let I:=oddFamily H'
      let C:=max H' (max (max 3 (lowerSevenFamily H').cap) (I.sup (fun p=>(deepBase p).card)))
      let T:=2*(A₀+2*max H' 8)+3
      let V:=max (Nat.log 2 (H'*T)) (Nat.log 2 (8*H'+8))
      let W:=max (8*H') (2^(V+3))
      let P:=12*((oddFamily D).lcm (fun p=>p-1))
      let Q:=10000*(N+1)
      let U:=((C*I.card+1)*Q)^2+4*H'*2^(2*V+6)+W*Q+16*(D₀+2*max H' 8+1)+N+1000
      ∃ B>N, B≤125*2^(((201*(Nat.log 2 (I.sup id)+2))^I.card*P^2)*(Nat.log 2 (U+I.sup id+100)+10)) ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,p.Prime→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-z|≤(1:ℚ)/(N+1) := by
  obtain ⟨A₀,hA₀⟩:=deep_prime_supply_uniform
  obtain ⟨D₀,hD₀⟩:=dyadic_prime_row_no_product
  obtain ⟨D,hD,hFull⟩:=eight_menu_full_eventually
  refine ⟨A₀,D₀,D,?_⟩
  intro H N z hz
  dsimp only
  let H':=max H 5
  let I:=oddFamily H'
  let C:=max H' (max (max 3 (lowerSevenFamily H').cap) (I.sup (fun p=>(deepBase p).card)))
  let T:=2*(A₀+2*max H' 8)+3
  let V:=max (Nat.log 2 (H'*T)) (Nat.log 2 (8*H'+8))
  let W:=max (8*H') (2^(V+3))
  let P:=12*((oddFamily D).lcm (fun p=>p-1))
  let Q:=10000*(N+1)
  have hI:∀ p∈I,p.Prime∧3≤p∧p≤H':=fun p hp=>oddFamily_props H' p hp
  have hP:0<P:=Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun p hp=>by have :=(oddFamily_props D p hp).2.1;omega)))
  have h3:3∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp [H'];omega,by decide⟩,by decide⟩
  have h5:5∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp [H'];omega,by decide⟩,by decide⟩
  obtain ⟨B,e,hB0,hBupper,hB2,h20,hlo,hpos,hpw,hhi,hper3,hper5,hB8,hA8⟩:=
    dyadic_logstep_aligned_endpoints I (fun p hp=>(hI p hp).2.1) P
      (((C*I.card+1)*Q)^2+(4*H'*2^(2*V+6))+W*Q+16*(D₀+2*max H' 8+1)+N+1000) hP
  obtain ⟨hBig,hPow,hWB,hMB,hN,hB⟩:=sum_five_bounds_trim (((C*I.card+1)*Q)^2) ((4*H'*2^(2*V+6))) (W*Q) (16*(D₀+2*max H' 8+1)) N 1000 B hB0
  have hQ:0<Q:=by dsimp [Q];omega
  have hQsq:Q^2≤B:=by
    have hh:Q≤(C*I.card+1)*Q:=by simpa using Nat.mul_le_mul_right Q (show 1≤C*I.card+1 by omega)
    exact (Nat.pow_le_pow_left hh 2).trans hBig
  let E:=Nat.log 2 B
  have hEB:2^E≤B:=Nat.pow_log_le_self _ (by omega)
  have hEB':B<2^(E+1):=Nat.lt_pow_succ_log_self (by decide) B
  have hPow':2^(2*V+6)≤B:=by
    have hmul:=Nat.mul_le_mul_right (2^(2*V+6)) (show 1≤4*H' by dsimp [H'];omega)
    exact (by simpa using hmul : 2^(2*V+6)≤4*H'*2^(2*V+6)).trans hPow
  have hE:2*V+6≤E:=Nat.le_log_of_pow_le (by decide:1<2) hPow'
  have hBigTrim:4*H'*2^(V+3)≤B:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) (show V+3≤2*V+6 by omega))).trans hPow
  have hEp:0<E:=by omega
  let A:ℕ:=(B+4)/5
  have hHQ:8*H'≤B:=by
    have hW:8*H'≤W:=le_max_left _ _
    have hQ1:1≤Q:=by omega
    have hh:=Nat.mul_le_mul_left W hQ1
    rw [Nat.mul_one] at hh
    exact hW.trans (hh.trans hWB)
  obtain ⟨J,hJ,hJE,hfit,hEV',hE3',htrim⟩:=dyadic_prime_trim_cap A B E H' V (by dsimp [H'];omega)
    (by dsimp [A];omega) hEB hEB' (by omega) hHQ hBigTrim hE
  let R:=E-J
  have hR:R≤E:=by dsimp [R];omega
  have hJR:E-R=J:=by dsimp [R];omega
  have hEV:V<E-R+1:=by rw [hJR];exact hEV'
  have hE3:3≤E-R+1:=by rw [hJR];exact hE3'
  have hper12_3:12∣e 3+1:=dvd_trans (dvd_mul_right 12 _) (hper3 h3)
  have hper12_5:12∣e 5+1:=dvd_trans (dvd_mul_right 12 _) (hper5 h5)
  have hperq3:∀ q∈oddFamily D,q-1∣e 3+1:=fun q hq=>dvd_trans (dvd_mul_of_dvd_right (Finset.dvd_lcm (f:=fun q:ℕ=>q-1) hq) 12) (hper3 h3)
  have hperq5:∀ q∈oddFamily D,q-1∣e 5+1:=fun q hq=>dvd_trans (dvd_mul_of_dvd_right (Finset.dvd_lcm (f:=fun q:ℕ=>q-1) hq) 12) (hper5 h5)
  obtain ⟨F,hF,hParity⟩:=constant_period_family_supply H' D A₀ B e hD (by dsimp [H'];omega) hB hlo hhi hpos
    hper12_3 hper12_5 hperq3 hperq5 hFull
    (fun p r v hp hr hv hbound=>hA₀ H' p r v I (anchorSet e) (hI p hp).1 (hI p hp).2.1 hr hv
      (oddFamily_props H' p hp).2.2 (fun q hq=>oddFamily_props H' q hq) (anchor_card e) hbound)
  obtain ⟨d,hd⟩:=hD₀ B J H' (anchorSet e) (by dsimp [H'];omega) hJ hfit hMB (anchor_card e)
    (anchor_v2_cap e hper12_3 hper12_5)
  have hdy:∀ j,0<j→j≤E-R→A<d j∧d j<B∧2≤d j∧(d j).factorization 2=j ∧
      (∀ q∈I,¬q∣d j)∧d j∉anchorSet e:=by
    intro j hj hj'
    obtain ⟨hl,hh,hval,hnd,havoid⟩:=hd j hj (by omega)
    refine ⟨by dsimp [A];omega,by omega,by omega,hval,fun p hp=>hnd p (hI p hp).1 (hI p hp).2.1 (oddFamily_props H' p hp).2.2,havoid⟩
  have hFB:((F.cap*I.card+1)*Q)^2≤B:=by
    have hh:=Nat.mul_le_mul_right I.card (show F.cap≤C from hF)
    have h':(F.cap*I.card+1)*Q≤(C*I.card+1)*Q:=Nat.mul_le_mul_right Q (by omega)
    exact (Nat.pow_le_pow_left h' 2).trans hBig
  have hZB:(dyadicTrim ((B+4)/5) B E R).card*Q≤B:=(Nat.mul_le_mul_right Q htrim).trans hWB
  obtain ⟨S,hS,hg,h2,hodd,herr⟩:=finite_joint_zero_trim F d 1 z hz hParity h3 h5 hlo hhi hB hpos hpw hper12_3 hper12_5 hEV hE3 hEB hEB' (by omega) hR hA8 hB8 h20 hdy hFB hQsq hZB
  refine ⟨B,hN,hBupper,S,hS,hg,?_,herr⟩
  intro p hp hpH
  by_cases h:p=2
  · subst p;exact h2
  have hpI:p∈oddFamily H':=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpH.trans (le_max_left _ _),hp⟩,by have :=hp.two_le;omega⟩
  exact hodd p hpI
#print axioms all_finite_prime_target_mass_logstep
end Erdos287.FreeLayerLift
