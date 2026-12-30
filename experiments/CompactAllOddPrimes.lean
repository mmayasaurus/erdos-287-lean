import CompactOddBudget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem all_odd_prime_targets (H N:ℕ):∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
    (∀ p:ℕ,p.Prime→3≤p→p≤H→(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
    |bandMass S-1|≤(1:ℚ)/(N+1) := by
  let H':=max H 5
  let I:=oddFamily H'
  let K:=max 3 (lowerSevenFamily H').cap
  let C:=1000*(N+1)
  let R:=12*(∏ p∈I,(p-1))
  have hR:0<R:=by
    dsimp [R]
    apply Nat.mul_pos (by decide)
    exact Finset.prod_pos (fun p hp=>by have :=(oddFamily_props H' p hp).2.1;omega)
  have hIp:∀ p∈I,3≤p:=fun p hp=>(oddFamily_props H' p hp).2.1
  have h3:3∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp [H'];omega,by decide⟩,by decide⟩
  have h5:5∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by dsimp [H'];omega,by decide⟩,by decide⟩
  obtain ⟨B,e,hN,h2,h20,hlo,hpos,hpw,hhi,hper⟩:=period_aligned_endpoints I hIp R (((K*I.card+1)*C)^2+N+1000) hR
  let U:=I.biUnion (oddRow H' e)
  let A:ℕ:=(B+4)/5
  have hB:1000≤B:=by omega
  have hBig:((K*I.card+1)*C)^2≤B:=by omega
  have hC:0<C:=by dsimp [C];omega
  have hbud:U.card*C≤B:=odd_pool_budget H' B C e hC hBig hpw
  have hper12:∀ p∈I,12∣e p+1:=fun p hp=>dvd_trans (dvd_mul_right 12 _) (hper p hp)
  have hperq:∀ p∈I,∀ q∈I,q-1∣e p+1:=by
    intro p hp q hq
    have hd:q-1∣∏ q∈I,(q-1):=Finset.dvd_prod_of_mem (fun q:ℕ=>q-1) hq
    exact dvd_trans (dvd_mul_of_dvd_right hd 12) (hper p hp)
  obtain ⟨a,ha⟩:=h20
  have hAeq:A=4*a:=by dsimp [A];omega
  have ha':0<a:=by omega
  have hA:0<A:=by omega
  have hAq:(0:ℚ)<A:=by exact_mod_cast hA
  have hBq:(B:ℚ)=5*A:=by exact_mod_cast (show B=5*A by omega)
  have hcard100:U.card*1000≤B:=by
    have hh:=Nat.mul_le_mul_left U.card (show 1000≤C by dsimp [C];omega)
    exact hh.trans hbud
  have hcardQ:(U.card:ℚ)*1000≤B:=by exact_mod_cast hcard100
  have hmass:=mandatory_quarter_mass a ha'
  have hm:bandMass (mandatoryBand A B)+2*(U.card:ℚ)/A≤1:=by
    have hh:bandMass (mandatoryBand A B)≤23/24+2/(A:ℚ):=by
      rw [hAeq,ha]
      push_cast
      exact hmass
    have ha50:(200:ℚ)≤A:=by exact_mod_cast (show 200≤A by dsimp [A];omega)
    have hd:2/(A:ℚ)≤1/100:=by apply (div_le_iff₀ hAq).2;linarith
    have hd2:2*(U.card:ℚ)/A≤1/100:=by apply (div_le_iff₀ hAq).2;linarith
    linarith
  have hUF:U⊆Finset.Icc A B:=by
    intro d hd
    obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
    have hg:=odd_row_geometry H' B e p hp (hlo p hp) (hhi p hp) hB d hd
    exact Finset.mem_Icc.mpr ⟨hg.1.le,hg.2.1.le⟩
  have hf:1≤bandMass (Finset.Icc A B\U):=by
    have hfull:=full_five_mass A hA
    rw [show 5*A=B by omega] at hfull
    have hmass:=bandMass_le_card U A hA (fun d hd=>(Finset.mem_Icc.mp (hUF hd)).1)
    have hmass':bandMass U≤1/200:=hmass.trans (by apply (div_le_iff₀ hAq).2;linarith)
    have hs:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hUF
    change bandMass (Finset.Icc A B\U)+bandMass U=bandMass (Finset.Icc A B) at hs
    linarith
  obtain ⟨S,hS,hg,hmod,herr⟩:=odd_pool_near H' B e hB hlo hhi hpos hpw hper12 hperq h3 h5 hm hf
  refine ⟨B,by omega,S,hS,hg,?_,?_⟩
  · intro p hp h3p hH
    have hpI:p∈I:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hH.trans (le_max_left _ _),hp⟩,h3p⟩
    rw [Nat.log_eq_of_pow_le_of_lt_pow (hpw p hpI) (by have :=hhi p hpI;omega)]
    exact hmod p hpI
  · apply herr.trans
    change (1+(U.card:ℚ))/(A:ℚ)≤1/((N:ℚ)+1)
    have hbudq:(U.card:ℚ)*1000*((N:ℚ)+1)≤B:=by
      have hh:U.card*1000*(N+1)≤B:=by dsimp [C] at hbud;simpa [Nat.mul_assoc] using hbud
      exact_mod_cast hh
    have hNq:(0:ℚ)<(N:ℚ)+1:=by positivity
    have hNC:1000*(N+1)≤B:=by
      have hcl:C≤(K*I.card+1)*C:=by simpa using Nat.mul_le_mul_right C (show 1≤K*I.card+1 by omega)
      have hsq:(K*I.card+1)*C≤((K*I.card+1)*C)^2:=by
        let t:=(K*I.card+1)*C
        have ht:0<t:=by dsimp [t];positivity
        change t≤t^2
        nlinarith
      exact hcl.trans (hsq.trans hBig)
    have hNCq:(1000:ℚ)*((N:ℚ)+1)≤B:=by exact_mod_cast hNC
    rw [div_le_div_iff₀ hAq hNq]
    nlinarith
#print axioms all_odd_prime_targets
end Erdos287.FreeLayerLift
