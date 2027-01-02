import CompactPengTupleTotient
import Mathlib.Tactic
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
inductive PrimeState (k : ℕ)
  | absent
  | left (i : Fin k)
  | right (i : Fin k)
  | both (i : Fin k)
  deriving DecidableEq, Fintype

instance (k : ℕ) : Zero (PrimeState k) := ⟨PrimeState.absent⟩

abbrev OutsidePrime (W : ℕ) := {p : ℕ // p.Prime ∧ ¬p ∣ W}

abbrev PrimeDecoration (k W : ℕ) := OutsidePrime W →₀ PrimeState k

def leftPrimes {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) : Finset (OutsidePrime W) :=
  a.support.filter fun p ↦ a p = PrimeState.left i ∨ a p = PrimeState.both i

def rightPrimes {k W : ℕ} (a : PrimeDecoration k W) (i : Fin k) : Finset (OutsidePrime W) :=
  a.support.filter fun p ↦ a p = PrimeState.right i ∨ a p = PrimeState.both i

def assemble {k W : ℕ} (a : PrimeDecoration k W) : (Fin k → ℕ) × (Fin k → ℕ) :=
  (fun i ↦ ∏ p ∈ leftPrimes a i, (p : ℕ), fun i ↦ ∏ p ∈ rightPrimes a i, (p : ℕ))

theorem prime_dvd_product_iff {W : ℕ} (p : OutsidePrime W) (S : Finset (OutsidePrime W)) :
    (p : ℕ) ∣ ∏ q ∈ S, (q : ℕ) ↔ p ∈ S := by
  constructor
  · intro h
    have hp : Nat.Prime (p : ℕ) := p.property.1
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hpq' : p = q := Subtype.ext ((q.property.1.dvd_iff_eq p.property.1.ne_one).mp hpq).symm
    exact hpq'.symm ▸ hq
  · intro hp
    exact Finset.dvd_prod_of_mem _ hp

theorem product_primes_squarefree {W : ℕ} (S : Finset (OutsidePrime W)) :
    Squarefree (∏ p ∈ S, (p : ℕ)) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes p.property.1 q.property.1).mpr (fun h ↦ hpq (Subtype.ext h))
  · intro p _
    exact p.property.1.squarefree

theorem assemble_squarefree {k W : ℕ} (a : PrimeDecoration k W) :
    (∀ i, Squarefree ((assemble a).1 i)) ∧ (∀ i, Squarefree ((assemble a).2 i)) :=
  ⟨fun _ ↦ product_primes_squarefree _, fun _ ↦ product_primes_squarefree _⟩

theorem prime_dvd_assemble_left {k W : ℕ} (a : PrimeDecoration k W) (p : OutsidePrime W) (i : Fin k) :
    (p : ℕ) ∣ (assemble a).1 i ↔ a p = PrimeState.left i ∨ a p = PrimeState.both i := by
  rw [assemble, prime_dvd_product_iff]
  simp only [leftPrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> rw [h] <;>
      change _ ≠ PrimeState.absent <;> intro hz <;> cases hz

theorem prime_dvd_assemble_right {k W : ℕ} (a : PrimeDecoration k W) (p : OutsidePrime W) (i : Fin k) :
    (p : ℕ) ∣ (assemble a).2 i ↔ a p = PrimeState.right i ∨ a p = PrimeState.both i := by
  rw [assemble, prime_dvd_product_iff]
  simp only [rightPrimes, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> rw [h] <;>
      change _ ≠ PrimeState.absent <;> intro hz <;> cases hz

theorem assemble_injective {k W : ℕ} : Function.Injective (assemble (k := k) (W := W)) := by
  intro a b hab
  apply Finsupp.ext
  intro p
  have hleft : ∀ i, (a p = PrimeState.left i ∨ a p = PrimeState.both i) ↔
      (b p = PrimeState.left i ∨ b p = PrimeState.both i) := by
    intro i
    rw [← prime_dvd_assemble_left, ← prime_dvd_assemble_left, hab]
  have hright : ∀ i, (a p = PrimeState.right i ∨ a p = PrimeState.both i) ↔
      (b p = PrimeState.right i ∨ b p = PrimeState.both i) := by
    intro i
    rw [← prime_dvd_assemble_right, ← prime_dvd_assemble_right, hab]
  cases ha : a p <;> cases hb : b p <;> simp_all


#print axioms assemble_injective
#print axioms assemble_squarefree
end
end Erdos287.CompactPole
