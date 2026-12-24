module
public import W220
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287

/-- The exact open hypothesis needed to promote the prime-power
window method to a global exclusion: an eligible neighboring
prime-power multiple pair for each sufficiently large maximum.
This is a reduction, not a proof of the hypothesis. -/
theorem prime_power_coverage_conditional (B : Nat)
    (hB : intervalExcluded 2 B)
    (hcover : ∀ M : Nat, B<M → ∃ p t q n k l : Nat,
      p.Prime ∧ q.Prime ∧ p^(t+1)∣n ∧ q∣n+1 ∧
      M<(k+1)*p^(t+1) ∧ M<(l+1)*q ∧
      ((List.range' 1 k).map (fun c=>listLCM (List.range' 1 k)/c)).sum<p ∧
      ((List.range' 1 l).map (fun c=>listLCM (List.range' 1 l)/c)).sum<q ∧
      0<n/5000 ∧ n+1≤M ∧ M≤13590*(n/5000)) :
    ∀ M : Nat, intervalExcluded 2 M := by
  intro M xs m hx hm hmax hlo hhi
  by_cases h : m≤B
  · exact hB xs m hx hm hmax hlo h
  · obtain ⟨p,t,q,n,k,l,hp,hq,hpn,hqn,hk,hl,ha,hb,hblock,hn,hu⟩ := hcover m (by omega)
    exact prime_power_adjacent_window p t q n m k l hp hq hpn hqn hk hl ha hb hblock hu
      xs m hx hm hmax hn (le_refl _)

#print axioms prime_power_coverage_conditional
end Erdos287
