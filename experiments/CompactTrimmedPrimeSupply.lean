import CompactPrimeDeepSupply
import CompactTrimContactCount
open scoped BigOperators Topology
open Filter
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- The same short prime band supplies an arbitrary prescribed
finite number of disjoint multiplier tags. -/
theorem eventually_many_large_primes : ∀ L:ℕ,∃ C:ℕ,∀ H X:ℕ,C+2*max H 8≤X→
    ∃ Q:Finset ℕ,L≤Q.card∧∀ t∈Q,t.Prime∧max H 8<t∧7*t>6*X+12∧9*X<10*t∧t≤X:=by
  intro L
  obtain ⟨B,hB⟩:=Erdos287.eventually_prime_count_band (9/10) 1 (by norm_num) (by norm_num) (by norm_num)
  have ht: Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0) :=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hev:=ht.eventually_lt_const (show (0:ℝ)<1/(100*((L:ℝ)+1)) by positivity)
  have hN:=tendsto_natCast_atTop_atTop.eventually hev
  rw [eventually_atTop] at hN
  obtain ⟨D,hD⟩:=hN
  refine ⟨B+D+100,?_⟩
  intro H X hX
  obtain ⟨Q,hcard,hQ⟩:=hB X (by omega)
  have hx:(0:ℝ)<X:=by exact_mod_cast (show 0<X by omega)
  have hh:=hD X (by omega)
  change Real.log (X:ℝ)/(X:ℝ)<1/(100*((L:ℝ)+1)) at hh
  have hlog:= (div_lt_iff₀ hx).mp hh
  have hlog':100*((L:ℝ)+1)*Real.log (X:ℝ)<X:=by
    have hh':0<100*((L:ℝ)+1):=by positivity
    have hd:Real.log (X:ℝ)* (100*((L:ℝ)+1))<X:=by
      apply (lt_div_iff₀ hh').mp
      simpa [one_div,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hlog
    nlinarith
  refine ⟨Q,?_,?_⟩
  · by_contra! hn
    have hn':(Q.card:ℝ)≤L:=by exact_mod_cast (show Q.card≤L by omega)
    have hln:0≤Real.log (X:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
    have hm:=mul_le_mul_of_nonneg_right hn' hln
    norm_num at hcard
    nlinarith only [hcard,hm,hlog',hln]
  · intro t ht
    obtain ⟨hp,hl,hu⟩:=hQ t ht
    have hl':9*X<10*t:=by exact_mod_cast (show 9*(X:ℝ)<10*(t:ℝ) by linarith)
    have hu':t≤X:=by exact_mod_cast (by simpa using hu : (t:ℝ)≤X)
    exact ⟨hp,by omega,by omega,hl',hu'⟩

/-- The previous four-blocker restriction is unnecessary. Any finite
blocked set can be avoided once the available prime tags outnumber it. -/
theorem deep_prime_supply_many : ∀ L:ℕ,∃ C:ℕ,∀ H p r v:ℕ,∀ P K:Finset ℕ,
    p.Prime→3≤p→0<r→0<v→p≤H→
    (∀ q∈P,q.Prime∧3≤q∧q≤H)→K.card<L→
    2*(C+2*max H 8)+3≤p^(r-1)→
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
          k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈P,p≤q→¬q∣k)∧v*k∉K) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  intro L
  obtain ⟨C,hC⟩:=eventually_many_large_primes L
  refine ⟨C,?_⟩
  intro H p r v P K hp h3 hr hv hpH hP hK hbig
  obtain ⟨hhi,hlo⟩:=deep_fixed_width p r hp h3 hr
  obtain ⟨Q,hcard,hQ⟩:=hC H (deepHi p r) (by omega)
  exact deep_prime_cofactor_menu H p r v P K Q hp h3 hr hv hpH hP
    (fun t ht=>by obtain ⟨htp,htb,hl,_,hh⟩:=hQ t ht;exact ⟨htp,htb,by omega,hh⟩) (by omega)
#print axioms eventually_many_large_primes
#print axioms deep_prime_supply_many
end Erdos287.FreeLayerLift
