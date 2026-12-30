import CompactPrimeDeepCofactor
import AnchorQuantitativePrimeBand
open scoped BigOperators Topology
open Filter
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem deep_fixed_width (p r:ℕ) (hp:p.Prime) (h3:3≤p) (hr:0<r):
    p^(r-1)≤2*deepHi p r+2 ∧ 7*deepLo p r≤6*deepHi p r+12 := by
  have he:p^r=p*p^(r-1):=by rw [←pow_succ',show r-1+1=r by omega]
  by_cases h:p=3
  · subst p
    simp [deepLo,deepHi]
    rw [he]
    omega
  by_cases h5:p=5
  · subst p
    simp [deepLo,deepHi]
    rw [he]
    omega
  by_cases h13:p<13
  · simp only [deepLo,deepHi,if_neg h,if_neg h5,if_pos h13]
    omega
  · simp only [deepLo,deepHi,if_neg h,if_neg h5,if_neg h13]
    omega

theorem eventually_five_large_primes : ∃ C:ℕ,∀ H X:ℕ,C+2*max H 8≤X→
    ∃ Q:Finset ℕ,5≤Q.card∧∀ t∈Q,t.Prime∧max H 8<t∧7*t>6*X+12∧t≤X:=by
  obtain ⟨B,hB⟩:=Erdos287.eventually_prime_count_band (9/10) 1 (by norm_num) (by norm_num) (by norm_num)
  have ht: Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0) :=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hev:=ht.eventually_lt_const (show (0:ℝ)<1/100 by norm_num)
  have hN:=tendsto_natCast_atTop_atTop.eventually hev
  rw [eventually_atTop] at hN
  obtain ⟨D,hD⟩:=hN
  refine ⟨B+D+100,?_⟩
  intro H X hX
  obtain ⟨Q,hcard,hQ⟩:=hB X (by omega)
  have hx:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
  have hh:=hD X (by omega)
  change Real.log (X:ℝ)/(X:ℝ)<1/100 at hh
  have hlog:= (div_lt_iff₀ hx).mp hh
  refine ⟨Q,?_,?_⟩
  · by_contra! hn
    have hn':(Q.card:ℝ)≤4:=by exact_mod_cast (show Q.card≤4 by omega)
    have hln:0≤Real.log (X:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
    have hm:=mul_le_mul_of_nonneg_right hn' hln
    norm_num at hcard
    linarith
  · intro t ht
    obtain ⟨hp,hl,hu⟩:=hQ t ht
    have hl':9*X<10*t:=by exact_mod_cast (show 9*(X:ℝ)<10*(t:ℝ) by linarith)
    have hu':t≤X:=by exact_mod_cast (by simpa using hu : (t:ℝ)≤X)
    exact ⟨hp,by omega,by omega,hu'⟩

theorem deep_prime_supply_uniform : ∃ C:ℕ,∀ H p r v:ℕ,∀ P K:Finset ℕ,
    p.Prime→3≤p→0<r→0<v→p≤H→
    (∀ q∈P,q.Prime∧3≤q∧q≤H)→K.card≤4→
    2*(C+2*max H 8)+3≤p^(r-1)→
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
          k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈P,p≤q→¬q∣k)∧v*k∉K) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  obtain ⟨C,hC⟩:=eventually_five_large_primes
  refine ⟨C,?_⟩
  intro H p r v P K hp h3 hr hv hpH hP hK hbig
  obtain ⟨hhi,hlo⟩:=deep_fixed_width p r hp h3 hr
  obtain ⟨Q,hcard,hQ⟩:=hC H (deepHi p r) (by omega)
  exact deep_prime_cofactor_menu H p r v P K Q hp h3 hr hv hpH hP
    (fun t ht=>by obtain ⟨htp,htb,hl,hh⟩:=hQ t ht;exact ⟨htp,htb,by omega,hh⟩) (by omega)

#print axioms deep_fixed_width
#print axioms eventually_five_large_primes
#print axioms deep_prime_supply_uniform
end Erdos287.FreeLayerLift
