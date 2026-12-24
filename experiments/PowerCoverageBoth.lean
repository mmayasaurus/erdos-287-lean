module
public import ReversePowerWindow
public import PowerCoverageConditional
@[expose] public section
namespace Erdos287

/-- Coverage now permits large powers on either side, or both sides.
The infinite coverage hypothesis is still unproved. -/
theorem prime_power_coverage_both_conditional (B : Nat)
    (hB : intervalExcluded 2 B)
    (hcover : ∀ M : Nat, B<M → ∃ p t q u n k l : Nat,
      p.Prime ∧ q.Prime ∧ p^(t+1)∣n ∧ q^(u+1)∣n+1 ∧
      M<(k+1)*p^(t+1) ∧ M<(l+1)*q^(u+1) ∧
      ((List.range' 1 k).map (fun c=>listLCM (List.range' 1 k)/c)).sum<p ∧
      ((List.range' 1 l).map (fun c=>listLCM (List.range' 1 l)/c)).sum<q ∧
      0<n/5000 ∧ n+1≤M ∧ M≤13590*(n/5000)) :
    ∀ M : Nat, intervalExcluded 2 M := by
  intro M xs m hx hm hmax hlo hhi
  by_cases h : m≤B
  · exact hB xs m hx hm hmax hlo h
  · obtain ⟨p,t,q,u,n,k,l,hp,hq,hpn,hqn,hk,hl,ha,hb,hblock,hn,hu⟩ := hcover m (by omega)
    exact prime_power_adjacent_window_both p t q u n m k l hp hq hpn hqn hk hl ha hb hblock hu
      xs m hx hm hmax hn (le_refl _)

/-- A positive-density theorem for integer pairs with suitably large prime
factors, with a quantitative multiplicative coverage bound, suffices.
The exponents can vary from pair to pair, giving a weaker hypothesis
than requiring a fixed prime polynomial to represent primes. -/
theorem prime_power_coverage_interval (B : Nat)
    (hB : intervalExcluded 2 B)
    (hcover : ∀ M : Nat, B<M → ∃ p t q u n k l : Nat,
      p.Prime ∧ q.Prime ∧ p^(t+1)∣n ∧ q^(u+1)∣n+1 ∧
      13590*(n/5000)<(k+1)*p^(t+1) ∧
      13590*(n/5000)<(l+1)*q^(u+1) ∧
      ((List.range' 1 k).map (fun c=>listLCM (List.range' 1 k)/c)).sum<p ∧
      ((List.range' 1 l).map (fun c=>listLCM (List.range' 1 l)/c)).sum<q ∧
      0<n/5000 ∧ n+1≤M ∧ M≤13590*(n/5000)) :
    ∀ M : Nat, intervalExcluded 2 M := by
  apply prime_power_coverage_both_conditional B hB
  intro M hM
  obtain ⟨p,t,q,u,n,k,l,hp,hq,hpn,hqn,hk,hl,ha,hb,hblock,hn,hu⟩ := hcover M hM
  exact ⟨p,t,q,u,n,k,l,hp,hq,hpn,hqn,hu.trans_lt hk,hu.trans_lt hl,ha,hb,hblock,hn,hu⟩

#print axioms prime_power_coverage_both_conditional
#print axioms prime_power_coverage_interval
end Erdos287
