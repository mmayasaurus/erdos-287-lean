module
public import Std
@[expose] public section
namespace Erdos287
/-- If each reserved site's two neighbors are already selected,
changing any reserved sites cannot destroy the gap-two rule. -/
theorem reserve_gap_safe (A U : Nat) (b c : Nat→Bool) (R : Nat→Prop)
    (hgap : ∀ n,A≤n → n<U → b n=true ∨ b (n+1)=true)
    (hfixed : ∀ n,¬ R n → c n=b n)
    (hprotect : ∀ n,A≤n → n<U →
      (R n → ¬R (n+1) ∧ b (n+1)=true) ∧
      (R (n+1) → ¬R n ∧ b n=true)) :
    ∀ n,A≤n → n<U → c n=true ∨ c (n+1)=true := by
  intro n hn hu
  by_cases hR : R n
  · have h := (hprotect n hn hu).1 hR
    exact Or.inr ((hfixed _ h.1).trans h.2)
  · by_cases hR' : R (n+1)
    · have h := (hprotect n hn hu).2 hR'
      exact Or.inl ((hfixed _ h.1).trans h.2)
    · simpa [hfixed n hR,hfixed (n+1) hR'] using hgap n hn hu
#print axioms reserve_gap_safe
end Erdos287
