import CompactPengPairRootDensityGeneral
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Exact product density for a squarefree root with primes above rho,
given that no root prime appears on another coordinate. A capped marked
row cannot contain any of those primes. -/
theorem compact_capped_root_density {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) (u:ℝ→ℝ) (a h N:ℝ)
    (W y q:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d f:Fin k→ℕ)
    (hd:d∈(compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he).support)
    (hf:f∈(compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he).support)
    (hAllowed:compactTupleAllowed W (d,f)) (hq:Squarefree q) (hWq:q.Coprime W)
    (hlarge:∀ p:ℕ,p.Prime→p∣q→y<p)
    (hothers:∀ l,l≠e (.inl 1)→q.Coprime (Nat.lcm (d l) (f l))):
    compactPrimeDensity W (compactRootAugment d (e (.inl 1)) q) f=compactPrimeDensity W d f/(q.totient:ℝ):=by
  have hd':=compact_capped_support_shape e u a h N W y A ha ha' hh hcap hN he d hd
  have hf':=compact_capped_support_shape e u a h N W y A ha ha' hh hcap hN he f hf
  apply compact_new_root_density W q d f _ hAllowed hq hWq
  intro l
  by_cases hl:l=e (.inl 1)
  · subst l
    apply Nat.coprime_of_dvd'
    intro p hp hpq hpl
    have hpl':p∣d (e (.inl 1))∨p∣f (e (.inl 1)):=
      hp.dvd_mul.mp (hpl.trans (Nat.lcm_dvd_mul _ _))
    exact False.elim ((not_le_of_gt (hlarge p hp hpq)) (hpl'.elim (hd'.2.2.2 p hp) (hf'.2.2.2 p hp)))
  · exact hothers l hl
#print axioms compact_capped_root_density
end
end Erdos287.CompactPole
