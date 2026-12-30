import CompactConstantPeriodFamily
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H V:ℕ} {e:ℕ→ℕ} {K:Finset ℕ}
theorem zero_row_geometry (F:AdaptedMenuFamily H 0 V e K) (B p:ℕ) (hp:p∈oddFamily H) (hParity:∀ p∈oddFamily H,∀ i<e p,∀ k∈F.menu p i,Even k∨p=3∨p=5)
    (hlo:94*p^(e p+1)<100*B) (hhi:100*B<99*p^(e p+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈F.row p):
    (B+4)/5<d ∧ d<B ∧ (Even d∨(p=3∧d=3^(e 3))∨(p=5∧d=5^(e 5))) ∧
      p∣d ∧ d.factorization 2≤V ∧ (∀ q∈oddFamily H,p<q→¬q∣d) := by
  obtain ⟨i,hi,hdi⟩:=Finset.mem_biUnion.mp hd
  have hi':=Finset.mem_range.mp hi
  obtain ⟨h1,h2,hpar,hpd,hval,hnd,_⟩:=F.layer_geometry B p i hp hi' hlo hhi hB d hdi
  refine ⟨h1,h2,?_,hpd,hval,hnd⟩
  rcases hpar with he|⟨hi0,he⟩
  · exact Or.inl he
  · have hk:d/p^(e p-i)=1:=by rw [hi0, Nat.sub_zero,he,Nat.div_self (pow_pos (oddFamily_props H p hp).1.pos _)]
    obtain ⟨k,hk',hke⟩:=Finset.mem_image.mp hdi
    have hpow:0<p^(e p-i):=pow_pos (oddFamily_props H p hp).1.pos _
    have hk1:k=1:=by rw [←hk,←hke,Nat.mul_div_cancel_left _ hpow]
    rcases hParity p hp i hi' k hk' with hev|h3|h5
    · exact False.elim ((by decide:¬Even 1) (hk1 ▸ hev))
    · subst p;exact Or.inr (Or.inl ⟨rfl,he⟩)
    · subst p;exact Or.inr (Or.inr ⟨rfl,he⟩)

#print axioms zero_row_geometry
end Erdos287.FreeLayerLift.AdaptedMenuFamily
