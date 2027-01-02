import CompactPengDecorationSurject
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactTupleMarked {k:ℕ} (W y:ℕ) (i j:Fin k) (d:(Fin k→ℕ)×(Fin k→ℕ)):Prop:=
  compactTupleAllowed W d ∧ (d.1 i=1 ∧ d.2 i=1) ∧
    (∀ p:ℕ,p.Prime→(p∣d.1 j∨p∣d.2 j)→p≤y)

theorem compact_capped_allowed_iff {k W:ℕ} (y:ℕ) (i j:Fin k) (a:PrimeDecoration k W):
    compactCappedAllowed y i j a ↔ compactTupleMarked W y i j (assemble a) :=by
  constructor
  · intro ha
    refine ⟨compact_assemble_allowed a,compact_capped_mark_one y i j a ha,?_⟩
    intro p hp h
    have hpW:¬p∣W:=by
      intro hW
      have hcop:((assemble a).1 j).Coprime W ∧ ((assemble a).2 j).Coprime W:=(compact_assemble_allowed a).2.1 j
      rcases h with h|h
      · exact hp.not_dvd_one (hcop.1.gcd_eq_one ▸ Nat.dvd_gcd h hW)
      · exact hp.not_dvd_one (hcop.2.gcd_eq_one ▸ Nat.dvd_gcd h hW)
    exact compact_capped_mark_small y i j a ha ⟨p,hp,hpW⟩ h
  · intro hd p hp
    refine ⟨?_,?_⟩
    · by_contra hn
      have hbad:(a p=PrimeState.left i∨a p=PrimeState.both i)∨(a p=PrimeState.right i∨a p=PrimeState.both i):=by
        cases h:a p <;> simp_all [stateAllowed]
      rcases hbad with h|h
      · have hdiv: (p:ℕ)∣(assemble a).1 i:=(prime_dvd_assemble_left a p i).mpr h
        rw [hd.2.1.1] at hdiv
        exact p.property.1.not_dvd_one hdiv
      · have hdiv: (p:ℕ)∣(assemble a).2 i:=(prime_dvd_assemble_right a p i).mpr h
        rw [hd.2.1.2] at hdiv
        exact p.property.1.not_dvd_one hdiv
    · by_cases hp':(p:ℕ)≤y
      · exact Or.inl hp'
      · right
        by_contra hn
        have hbad:(a p=PrimeState.left j∨a p=PrimeState.both j)∨(a p=PrimeState.right j∨a p=PrimeState.both j):=by
          cases h:a p <;> simp_all [stateAllowed]
        rw [←prime_dvd_assemble_left,←prime_dvd_assemble_right] at hbad
        exact hp' (hd.2.2 p p.property.1 hbad)

/-- The capped states parameterize the marked tuples bijectively. -/
noncomputable def compactMarkedStateEquiv {k W:ℕ} (y:ℕ) (i j:Fin k) :
    {a:PrimeDecoration k W // compactCappedAllowed y i j a} ≃
      {d:(Fin k→ℕ)×(Fin k→ℕ) // compactTupleMarked W y i j d} :=
  Equiv.ofBijective (fun a=>⟨assemble a.1,(compact_capped_allowed_iff y i j a.1).mp a.2⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (assemble_injective (congrArg Subtype.val h))
    · intro d
      obtain ⟨a,ha⟩:=compact_assemble_surjective d.1 d.2.1
      refine ⟨⟨a,(compact_capped_allowed_iff y i j a).mpr (ha.symm ▸ d.2)⟩,Subtype.ext ha⟩)
#print axioms compact_capped_allowed_iff
#print axioms compactMarkedStateEquiv
end
end Erdos287.CompactPole
