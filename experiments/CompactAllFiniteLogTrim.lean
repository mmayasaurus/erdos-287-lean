import CompactFiniteActualTrim
import CompactAdaptedLogSupply
import CompactDyadicAlign
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open AdaptedMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sum_five_bounds_trim (a b c d f g B:ℕ) (h:a+b+c+d+f+g<B):
    a≤B ∧ b≤B ∧ c≤B ∧ d≤B ∧ f<B ∧ g≤B := by omega

theorem all_finite_prime_target_mass_log_trim (H N:ℕ) (z:ℚ) (hz:49/50≤z∧z≤6/5):∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
    (∀ p:ℕ,p.Prime→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
    |bandMass S-z|≤(1:ℚ)/(N+1) := by
  let H':=max H 5
  let I:=oddFamily H'
  let M:=∏ p∈I,p
  let C:=max (max 3 (lowerSevenFamily H').cap) (I.sup (fun p=>(deepBase p).card))
  let T:=200*(C*4+1)*(2*M)+200
  let L:=Nat.log 2 T+1
  let V:=max (Nat.log 2 (H'^L)) (Nat.log 2 (max H' 8))
  let W:=max (8*H') (2^(V+3))
  let P:=12*(∏ p∈I,(p-1))
  let Q:=10000*(N+1)
  have hI:∀ p∈I,p.Prime∧3≤p∧p∣M:=by
    intro p hp
    have hh:=oddFamily_props H' p hp
    exact ⟨hh.1,hh.2.1,Finset.dvd_prod_of_mem id hp⟩
  have hM:0<M:=Finset.prod_pos (fun p hp=>(hI p hp).1.pos)
  have hP:0<P:=Nat.mul_pos (by decide) (Finset.prod_pos (fun p hp=>by have :=(hI p hp).2.1;omega))
  have h3:3∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp [H'];omega,by decide⟩,by decide⟩
  have h5:5∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp [H'];omega,by decide⟩,by decide⟩
  obtain ⟨B,e,hB0,hB2,h20,hlo,hpos,hpw,hhi,hper,hB8,hA8⟩:=
    dyadic_aligned_endpoints I (fun p hp=>(hI p hp).2.1) P
      (((C*I.card+1)*Q)^2+(4*H'*2^(2*V+6))+W*Q+400*(M+1)+N+1000) hP
  obtain ⟨hBig,hPow,hWB,hMB,hN,hB⟩:=sum_five_bounds_trim (((C*I.card+1)*Q)^2) ((4*H'*2^(2*V+6))) (W*Q) (400*(M+1)) N 1000 B hB0
  have hQ:0<Q:=by dsimp [Q];omega
  have hQsq:Q^2≤B:=by
    have hh:Q≤(C*I.card+1)*Q:=by simpa using Nat.mul_le_mul_right Q (show 1≤C*I.card+1 by omega)
    exact (Nat.pow_le_pow_left hh 2).trans hBig
  have hL:0<L:=by dsimp [L];omega
  have hlarge:∀ p∈I,200*((deepBase p).card*(anchorSet e).card+1)*(2*M)+200≤p^L:=by
    intro p hp
    have hc:(deepBase p).card≤C:=le_trans (Finset.le_sup (f:=fun p=>(deepBase p).card) hp) (le_max_right _ _)
    have hh:=Nat.mul_le_mul hc (anchor_card e)
    have h' : 200*((deepBase p).card*(anchorSet e).card+1)*(2*M)+200≤T:=by
      dsimp [T]
      have hmul:=Nat.mul_le_mul_right (2*M) (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hh 1))
      omega
    have hpw:2^L≤p^L:=Nat.pow_le_pow_left (by have :=(hI p hp).2.1;omega) _
    exact h'.trans ((Nat.lt_pow_succ_log_self (by decide:1<2) T).le.trans hpw)
  obtain ⟨F,hF⟩:=adapted_family_log_supply H' L e (anchorSet e) (by dsimp [H'];omega) hL hlarge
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
  have hper12:∀ p∈I,12∣e p+1:=fun p hp=>dvd_trans (dvd_mul_right 12 _) (hper p hp)
  have hperq:∀ p∈I,∀ q∈I,q-1∣e p+1:=fun p hp q hq=>dvd_trans (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q:ℕ=>q-1) hq) 12) (hper p hp)
  obtain ⟨d,hd⟩:=dyadic_prime_row_supply B J H' M (anchorSet e) (by dsimp [H'];omega) hJ hM hfit hMB (anchor_card e)
    (anchor_v2_cap e (hper12 3 h3) (hper12 5 h5))
    (fun q hq h3q hqH=> (hI q (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqH,hq⟩,h3q⟩)).2.2)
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
  obtain ⟨S,hS,hg,h2,hodd,herr⟩:=finite_joint_actual_trim F d M z hz hL h3 h5 hlo hhi hB hpos hpw hper12 hperq hEV hE3 hEB hEB' (by omega) hR hA8 hB8 h20 hdy hFB hQsq hZB
  refine ⟨B,hN,S,hS,hg,?_,herr⟩
  intro p hp hpH
  by_cases h:p=2
  · subst p;exact h2
  have hpI:p∈oddFamily H':=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpH.trans (le_max_left _ _),hp⟩,by have :=hp.two_le;omega⟩
  exact hodd p hpI
#print axioms all_finite_prime_target_mass_log_trim
end Erdos287.FreeLayerLift
