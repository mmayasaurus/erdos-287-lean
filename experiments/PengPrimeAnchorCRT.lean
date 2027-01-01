import PengPrimePowerCRT
namespace Erdos287
/-- One maximal-valuation anchor edge for each prime suffices.
Instead of comparing every pair of edges, compare each edge
with the selected anchor at each of its prime powers. -/
theorem peng_prime_anchor_iff {ι:Type*} [DecidableEq ι]
    (E:Finset ι) (a d:ι→ℕ) (hD:∀ i∈E,0<d i)
    (anchor:ℕ→ι)
    (ha:∀ p:ℕ,p.Prime→anchor p∈E)
    (hmax:∀ p:ℕ,p.Prime→∀ i∈E,(d i).factorization p≤(d (anchor p)).factorization p):
    (∀ i∈E,∀ j∈E,a i≡a j [MOD Nat.gcd (d i) (d j)]) ↔
      ∀ p:ℕ,p.Prime→∀ i∈E,
        a i≡a (anchor p) [MOD p^((d i).factorization p)] := by
  constructor
  · intro h p hp i hi
    have hd:p^((d i).factorization p)∣d i:=
      (hp.pow_dvd_iff_le_factorization (hD i hi).ne').mpr le_rfl
    have he:p^((d i).factorization p)∣d (anchor p):=
      (hp.pow_dvd_iff_le_factorization (hD _ (ha p hp)).ne').mpr (hmax p hp i hi)
    exact (h i hi (anchor p) (ha p hp)).of_dvd (Nat.dvd_gcd hd he)
  · intro h
    apply (peng_prime_power_edge_iff E a d hD).mpr
    intro p hp k hk i hi j hj hdi hdj
    have hki: k≤(d i).factorization p:=(hp.pow_dvd_iff_le_factorization (hD i hi).ne').mp hdi
    have hkj: k≤(d j).factorization p:=(hp.pow_dvd_iff_le_factorization (hD j hj).ne').mp hdj
    exact ((h p hp i hi).of_dvd (Nat.pow_dvd_pow p hki)).trans
      ((h p hp j hj).of_dvd (Nat.pow_dvd_pow p hkj)).symm
#print axioms peng_prime_anchor_iff
end Erdos287
