import CompactPengPairRootAllDensity
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Scale-normalized exact expansion of the root reference into a
restricted sum of actual divisor tuples. The restriction is a single
cross-coordinate coprimality condition. -/
theorem compact_capped_root_main_factor {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) (u:ℝ→ℝ) (a h N:ℝ)
    (W y q:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (hq:Squarefree q) (hWq:q.Coprime W) (hlarge:∀ p:ℕ,p.Prime→p∣q→y<p):
    let lam:=compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he
    (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d (e (.inl 1)) q) f)=
      (∑ d∈lam.support,∑ f∈lam.support,if ∀ l,l≠e (.inl 1)→q.Coprime (Nat.lcm (d l) (f l))
        then lam d*lam f*compactPrimeDensity W d f else 0)/(q.totient:ℝ):=by
  classical
  let lam:=compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he
  change (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d (e (.inl 1)) q) f)=_
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro f hf
  rw [compact_capped_root_density_complete e u a h N W y q A ha ha' hh hcap hN he d f hd hf hq hWq hlarge]
  split_ifs <;> ring

/-- Collision error is concentrated entirely on divisor tuples whose
retained coordinates have a common factor with the sieve root. -/
theorem compact_capped_root_main_difference {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) (u:ℝ→ℝ) (a h N:ℝ)
    (W y q:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (hq:Squarefree q) (hWq:q.Coprime W) (hlarge:∀ p:ℕ,p.Prime→p∣q→y<p):
    let lam:=compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he
    (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d (e (.inl 1)) q) f)-
      (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)/(q.totient:ℝ)=
      -(∑ d∈lam.support,∑ f∈lam.support,if ∃ l,l≠e (.inl 1)∧¬q.Coprime (Nat.lcm (d l) (f l))
        then lam d*lam f*compactPrimeDensity W d f else 0)/(q.totient:ℝ):=by
  classical
  let lam:=compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he
  have H:=compact_capped_root_main_factor e u a h N W y q A ha ha' hh hcap hN he hq hWq hlarge
  change (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d (e (.inl 1)) q) f)- _=_
  rw [H,←sub_div]
  congr 1
  rw [←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases H':∀ l,l≠e (.inl 1)→q.Coprime (Nat.lcm (d l) (f l))
  · have hn:¬∃ l,l≠e (.inl 1)∧¬q.Coprime (Nat.lcm (d l) (f l)):=by tauto
    rw [if_pos H',if_neg hn]
    ring
  · have hp:∃ l,l≠e (.inl 1)∧¬q.Coprime (Nat.lcm (d l) (f l)):=by push_neg at H';exact H'
    rw [if_neg H',if_pos hp]
    ring
#print axioms compact_capped_root_main_factor
#print axioms compact_capped_root_main_difference
end
end Erdos287.CompactPole
