import HarmonicParityCycle
import Mathlib.Tactic
namespace Erdos287

/-- Two distinct contact sites in a harmonic triple cannot both
be odd. A cycle entering and leaving distinct sites thus has total
parity at most one per vertex. -/
theorem harmonic_contact_pair_parity (x y z a b : ℕ)
    (he : x*(y+z)=y*z)
    (ha : a=x∨a=y∨a=z) (hb : b=x∨b=y∨b=z) (hab : a≠b) :
    a%2+b%2≤1 := by
  have h := harmonic_three_parity x y z he
  simp only [Nat.odd_iff] at h
  have hx : x%2<2:=Nat.mod_lt _ (by decide)
  have hy : y%2<2:=Nat.mod_lt _ (by decide)
  have hz : z%2<2:=Nat.mod_lt _ (by decide)
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> omega

theorem adjacent_parity_sum (u v : ℕ) (h : u+1=v∨v+1=u) :
    u%2+v%2=1 := by
  rcases h with rfl|rfl
  · omega
  · omega

/-- Actual harmonic contacts around any finite directed cycle must
all enter through sites of a common parity, and each block must
contain an odd denominator. -/
theorem actual_harmonic_cycle_parity {I : Type*} [Fintype I] [DecidableEq I]
    (x y z inp outp : I→ℕ) (next : Equiv.Perm I)
    (he : ∀ i,x i*(y i+z i)=y i*z i)
    (hi : ∀ i,inp i=x i∨inp i=y i∨inp i=z i)
    (ho : ∀ i,outp i=x i∨outp i=y i∨outp i=z i)
    (hd : ∀ i,inp i≠outp i)
    (hcontact : ∀ i,outp i+1=inp (next i)∨inp (next i)+1=outp i) :
    (∀ i,inp i%2+outp i%2=1) ∧
    (∀ i,inp (next i)%2=inp i%2) ∧
    (∀ i,Odd (x i)∨Odd (y i)∨Odd (z i)) := by
  let ip : I→ℕ := fun i=>inp i%2
  let op : I→ℕ := fun i=>outp i%2
  have hb : ∀ i,ip i+op i≤1 := fun i=>harmonic_contact_pair_parity (x i) (y i) (z i) (inp i) (outp i) (he i) (hi i) (ho i) (hd i)
  have hc : ∀ i,op i+ip (next i)=1 := fun i=>adjacent_parity_sum _ _ (hcontact i)
  have hh := cycle_parity_conservation ip op next hb hc
  refine ⟨hh,same_entry_parity ip op next hb hc,?_⟩
  intro i
  have h := hh i
  dsimp [ip,op] at h
  have hh' : Odd (inp i)∨Odd (outp i) := by simp only [Nat.odd_iff];omega
  rcases hh' with h|h
  · rcases hi i with hh|hh|hh <;> rw [hh] at h <;> tauto
  · rcases ho i with hh|hh|hh <;> rw [hh] at h <;> tauto

#print axioms actual_harmonic_cycle_parity
end Erdos287
