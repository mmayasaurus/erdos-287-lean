import HighContactMandatoryCore
open scoped BigOperators
namespace Erdos287

/-- At scale M>K², high prime powers from distinct primes
have product greater than M. Therefore the mandatory geometry
is supported on at most O(r²) sites, independently of K. -/
theorem high_core_power_scale (P:Finset ℕ) (h:ℕ→ℕ) (a M K:ℕ)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ M≤K*p^h p)
    (hM:K*K<M) :
    let H:=highCarrierSupport (Finset.Icc 1 M) P (fun p=>p^h p)
    ∃ T⊆H,T.card≤2*P.card*(P.card-1)+2 ∧
      a∉H\T ∧ M∉H\T ∧ separatedHoles (H\T) := by
  apply high_geometric_core_bound
  · intro p hp
    have hh:=hP p hp
    have ht:p^1≤p^h p:=Nat.pow_le_pow_right hh.1.pos hh.2.1
    simpa using hh.1.one_lt.trans_le (by simpa using ht)
  · intro p hp q hq hne
    have hp':=(hP p hp).1
    have hq':=(hP q hq).1
    refine ⟨((Nat.coprime_primes hp' hq').mpr hne).pow_left _ |>.pow_right _,?_⟩
    have h1:=Nat.mul_le_mul (hP p hp).2.2 (hP q hq).2.2
    by_contra! h
    have h2:=Nat.mul_le_mul_right (K*K) h
    have h3:=Nat.mul_lt_mul_of_pos_right hM (show 0<M by omega)
    nlinarith
#print axioms high_core_power_scale
end Erdos287
