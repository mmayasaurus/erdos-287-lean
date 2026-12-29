import CompactReserveAsymptotic
open Filter
open scoped BigOperators Topology
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0

theorem reserve_relative_zero (L:ℕ):
    ∀ ε:ℝ,0<ε→∃ B:ℕ,∀ b≥B,
      ((reserveUpTo L b).card:ℝ)≤ε*(Nat.primeCounting b:ℝ) := by
  intro ε hε
  have ht:Tendsto (fun k:ℕ=>(2:ℝ)^k) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K,hK⟩:=eventually_atTop.mp (ht.eventually_ge_atTop (2/ε))
  let a:ℕ:=2^(4*K)
  let q:=ordinalStep a
  have hq:q=2^K:=step_unbounded K
  have hqR:(2:ℝ)/ε≤(q:ℝ):=by rw [hq,Nat.cast_pow];norm_num;exact hK K le_rfl
  have hq0:(0:ℝ)<q:=by rw [hq];positivity
  have hbig:Tendsto (fun b:ℕ=>(Nat.primeCounting b:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  obtain ⟨B,hB⟩:=eventually_atTop.mp (hbig.eventually_ge_atTop (2*((a:ℝ)+1)/ε))
  refine ⟨B,?_⟩
  intro b hb
  have h:=ordinal_prime_count_upper L b a
  have h':((reserveUpTo L b).card:ℝ)≤(a:ℝ)+(Nat.primeCounting b/q:ℕ)+1:=by exact_mod_cast h
  have hd:((Nat.primeCounting b/q:ℕ):ℝ)*(q:ℝ)≤Nat.primeCounting b:=by
    exact_mod_cast Nat.div_mul_le_self (Nat.primeCounting b) q
  have h1:((Nat.primeCounting b/q:ℕ):ℝ)≤(Nat.primeCounting b:ℝ)/q:=(le_div_iff₀ hq0).2 hd
  have h2:(Nat.primeCounting b:ℝ)/q≤ε/2*(Nat.primeCounting b:ℝ):=by
    apply (div_le_iff₀ hq0).2
    have hq':2≤ε*(q:ℝ):=by nlinarith [(div_le_iff₀ hε).1 hqR]
    nlinarith [mul_le_mul_of_nonneg_right hq' (show (0:ℝ)≤Nat.primeCounting b by positivity)]
  have h3:(a:ℝ)+1≤ε/2*(Nat.primeCounting b:ℝ):=by
    have hh:= (div_le_iff₀ hε).mp (hB b hb)
    nlinarith
  linarith

theorem fixed_nonreserve_targets (F:TopMenuFamily):
    ∃ L X:ℕ, (∀ ε:ℝ,0<ε→∃ B:ℕ,∀ b≥B,
      ((reserveUpTo L b).card:ℝ)≤ε*(Nat.primeCounting b:ℝ)) ∧
    ∀ H N:ℕ,∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
      (∀ p:ℕ,(p∈F.primes ∨ (p.Prime ∧ 13≤p ∧ X≤p ∧ p≤H ∧ p∉ordinalPrimeReserve L)) →
        (p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
      |bandMass S-1|≤(1:ℚ)/(N+1) := by
  let L:=F.primes.sup id
  obtain ⟨D,hD⟩:=reserve_supply L
  let X:=D+L+13
  have hOld:∀ p∈F.primes,p<X ∧ p∉ordinalPrimeReserve L:=by
    intro p hp
    have hl:p≤L:=Finset.le_sup (f:=id) hp
    exact ⟨by omega,fun hh=>(not_lt_of_ge hl) hh.2.1⟩
  exact ⟨L,X,reserve_relative_zero L,fun H N=>
    F.reserve_family_near_one (ordinalPrimeReserve L) X hOld (fun p _ _ hp _=>hD p (by omega)) H N⟩

#print axioms reserve_relative_zero
#print axioms fixed_nonreserve_targets
end Erdos287.FreeLayerLift.TopMenuFamily
