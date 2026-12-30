import CompactAdaptedRows
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H L V:ℕ} {e:ℕ→ℕ} {K:Finset ℕ}
def anchorSet (e:ℕ→ℕ):Finset ℕ := {3^(e 3)-1,3^(e 3)+1,5^(e 5)-1,5^(e 5)+1}
theorem anchor_card (e:ℕ→ℕ):(anchorSet e).card≤4:=by
  unfold anchorSet
  apply (Finset.card_insert_le _ _).trans
  have hh:({3^(e 3)+1,5^(e 5)-1,5^(e 5)+1}:Finset ℕ).card≤3:=by
    apply (Finset.card_insert_le _ _).trans
    have hh:({5^(e 5)-1,5^(e 5)+1}:Finset ℕ).card≤2:=(Finset.card_insert_le _ _).trans (by simp)
    omega
  omega

theorem row_geometry (F:AdaptedMenuFamily H L V e K) (B p:ℕ) (hp:p∈oddFamily H) (hL:0<L)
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
    by_cases h7:7≤p
    · have hM: F.menu p i=shallowMenu H p (i+1):=(F.props p hp i hi').2.2.2 (by omega)
      rw [hM,shallowMenu,if_pos h7,hk1] at hk'
      have hev:=((lowerSevenFamily H).bandK_props p (i+1) (oddFamily_large H p hp h7) (by omega)).2 1 hk'
      exact False.elim ((by decide:¬Even 1) hev.1)
    · rcases oddFamily_small H p hp h7 with rfl|rfl
      · exact Or.inr (Or.inl ⟨rfl,he⟩)
      · exact Or.inr (Or.inr ⟨rfl,he⟩)

#print axioms anchor_card
end Erdos287.FreeLayerLift.AdaptedMenuFamily
