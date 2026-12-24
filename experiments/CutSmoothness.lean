module
public import CutPersistence
public import BlockRationalTransport
@[expose] public section
namespace Erdos287
/-- A smooth suffix forces a smooth reduced prefix denominator.
Every prime factor of the prefix's reduced denominator must be
supplied by some selected suffix denominator. -/
theorem prefix_den_smooth (A B : List Nat) (Y : Nat)
    (hB : ∀ d∈B,0<d)
    (hsmooth : ∀ d∈B,∀ p:Nat,p.Prime→Y<p→¬p∣d)
    (hs : unitSum (A++B)=1) :
    ∀ p,p.Prime→Y<p→¬p∣(unitSum A).den := by
  intro p hp hy hdiv
  have hA : p^1∣(unitSum A).den := by simpa using hdiv
  obtain ⟨d,hd,hh⟩ := prefix_level_future_site A B p 1 hp (by decide) hB hA hs
  exact hsmooth d hd p hp hy (by simpa using hh)

/-- If the remaining interval does not contain a multiple of q,
a q-level debt at the cut cannot be repaired, independently of
all lower residue constraints. -/
theorem cut_interval_no_carrier (A B : List Nat) (p e lo hi : Nat)
    (hp : p.Prime) (he : 0<e)
    (hB : ∀ d∈B,0<d ∧ lo≤d ∧ d≤hi)
    (hno : ∀ d,lo≤d→d≤hi→¬p^e∣d)
    (hA : p^e∣(unitSum A).den)
    (hs : unitSum (A++B)=1) : False := by
  obtain ⟨d,hd,hdiv⟩ := prefix_level_future_site A B p e hp he (fun d hd=>(hB d hd).1) hA hs
  exact hno d (hB d hd).2.1 (hB d hd).2.2 hdiv

#print axioms prefix_den_smooth
#print axioms cut_interval_no_carrier
end Erdos287
