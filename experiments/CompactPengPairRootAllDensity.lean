import CompactPengPairCappedDensityFactor
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_augmented_allowed_implies {k:ℕ} (W q:ℕ) (d f:Fin k→ℕ) (j:Fin k)
    (h:compactTupleAllowed W (compactRootAugment d j q,f)):
    compactTupleAllowed W (d,f):=by
  have hd(l:Fin k):d l∣compactRootAugment d j q l:=by
    unfold compactRootAugment
    by_cases hl:l=j
    · subst l;rw [Function.update_self];exact Nat.dvd_lcm_left _ _
    · rw [Function.update_of_ne hl]
  refine ⟨fun l=>⟨(h.1 l).1.squarefree_of_dvd (hd l),(h.1 l).2⟩,
    fun l=>⟨(h.2.1 l).1.of_dvd_left (hd l),(h.2.1 l).2⟩,?_⟩
  intro i l hil
  have h1:Nat.lcm (d i) (f i)∣Nat.lcm (compactRootAugment d j q i) (f i):=
    Nat.lcm_dvd ((hd i).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  have h2:Nat.lcm (d l) (f l)∣Nat.lcm (compactRootAugment d j q l) (f l):=
    Nat.lcm_dvd ((hd l).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  exact ((h.2.2 hil).of_dvd_left h1).of_dvd_right h2

/-- Complete density formula for the actual capped source: every large
sieve root is either incompatible with the unmarked support, or introduces
its exact totient denominator. This includes originally inadmissible tuples. -/
theorem compact_capped_root_density_complete {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) (u:ℝ→ℝ) (a h N:ℝ)
    (W y q:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d f:Fin k→ℕ)
    (hd:d∈(compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he).support)
    (hf:f∈(compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he).support)
    (hq:Squarefree q) (hWq:q.Coprime W) (hlarge:∀ p:ℕ,p.Prime→p∣q→y<p):
    compactPrimeDensity W (compactRootAugment d (e (.inl 1)) q) f=
      if ∀ l,l≠e (.inl 1)→q.Coprime (Nat.lcm (d l) (f l))
      then compactPrimeDensity W d f/(q.totient:ℝ) else 0:=by
  classical
  by_cases H:∀ l,l≠e (.inl 1)→q.Coprime (Nat.lcm (d l) (f l))
  · rw [if_pos H]
    by_cases hAllow:compactTupleAllowed W (d,f)
    · exact compact_capped_root_density e u a h N W y q A ha ha' hh hcap hN he d f hd hf hAllow hq hWq hlarge H
    · have hnot:¬compactTupleAllowed W (compactRootAugment d (e (.inl 1)) q,f):=
        fun h=>hAllow (compact_augmented_allowed_implies W q d f _ h)
      simp [compactPrimeDensity,hAllow,hnot]
  · rw [if_neg H]
    push_neg at H
    obtain ⟨l,hl,hbad⟩:=H
    exact compact_root_density_collision W q d f _ l hl hbad
#print axioms compact_augmented_allowed_implies
#print axioms compact_capped_root_density_complete
end
end Erdos287.CompactPole
