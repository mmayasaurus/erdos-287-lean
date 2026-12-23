module
public import ReserveGapStrength
@[expose] public section
namespace Erdos287
/-- A fixed odd backbone preserves the gap rule while every even
site is available for independent modifications. -/
theorem odd_backbone_gap (b : Nat→Bool)
    (hodd : ∀ n,n%2=1 → b n=true) :
    ∀ n,b n=true ∨ b (n+1)=true := by
  intro n
  by_cases h : n%2=1
  · exact Or.inl (hodd n h)
  · exact Or.inr (hodd (n+1) (by omega))
/-- Reserve sets with even positive dilation, regardless of cofactor,
never touch odd backbone sites. -/
theorem even_dilation_respects_backbone (d n : Nat) (hd : d%2=0) (hm : d∣n) :
    n%2=0 := by
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.mul_mod,hd]
  simp
#print axioms odd_backbone_gap
#print axioms even_dilation_respects_backbone
end Erdos287
