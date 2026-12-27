import SurplusAffineCollapse
import MinCountAffine
open scoped BigOperators
namespace Erdos287

/-- Even for a single unit gap, adjacent switch pairs partition all
interior positions in an odd-width free segment. Its affine lattice
therefore equals the lattice of all individual interior weights. -/
theorem odd_min_pair_modulus_iff (w : ℕ→ℤ) (D g : ℤ) (a k : ℕ)
    (hw : ∀ d, a<d → d<a+2*k+1 → (d:ℤ)*w d=D) :
    (∀ j, 1≤j → j≤k → w (a+2*j-1) ≡ w (a+2*j) [ZMOD g]) ↔
    (∀ d, a<d → d<a+2*k+1 → g∣w d) := by
  constructor
  · intro hh d hd hdk
    let j := (d-a+1)/2
    have hj : 1≤j ∧ j≤k := by dsimp [j]; omega
    have hpos : a<a+2*j-1 := by omega
    have hpos2 : a+2*j-1<a+2*k+1 := by omega
    have heq : a+2*j-1+1=a+2*j := by omega
    have hm := (adjacent_cleared_divisibility w D g (a+2*j-1)
      (hw _ hpos hpos2) (by rw [heq];exact hw _ (by omega) (by omega))).mp
      (by rw [heq];exact hh j hj.1 hj.2)
    have hm2 : g∣w (a+2*j) := by simpa only [heq] using hm.2
    have he : d=a+2*j-1 ∨ d=a+2*j := by dsimp [j];omega
    rcases he with he|he
    · rw [he]; exact hm.1
    · rw [he]; exact hm2
  · intro hh j hj1 hjk
    have heq : a+2*j-1+1=a+2*j := by omega
    have hm := (adjacent_cleared_divisibility w D g (a+2*j-1)
      (hw _ (by omega) (by omega)) (by rw [heq];exact hw _ (by omega) (by omega))).mpr
      ⟨hh _ (by omega) (by omega),hh _ (by rw [heq];omega) (by rw [heq];omega)⟩
    simpa only [heq] using hm

#print axioms odd_min_pair_modulus_iff
end Erdos287
