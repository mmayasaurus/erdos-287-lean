import CompactTinyAnchorSeparation
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
noncomputable def oddFamily (H:ℕ):Finset ℕ := (Nat.primesLE H).filter (fun p=>3≤p)
noncomputable def oddRow (H:ℕ) (e:ℕ→ℕ) (p:ℕ):Finset ℕ :=
  if 7≤p then (lowerSevenFamily H).boundedRow p (e p) else tinyRow p (e p)

theorem oddFamily_props (H p:ℕ) (hp:p∈oddFamily H):p.Prime∧3≤p∧p≤H := by
  obtain ⟨h,hp'⟩:=Finset.mem_filter.mp hp
  exact ⟨(Nat.mem_primesLE.mp h).2,hp',(Nat.mem_primesLE.mp h).1⟩
theorem oddFamily_small (H p:ℕ) (hp:p∈oddFamily H) (h7:¬7≤p):p=3∨p=5 := by
  obtain ⟨hp',hl,hh⟩:=oddFamily_props H p hp
  interval_cases p <;> norm_num at *
theorem oddFamily_large (H p:ℕ) (hp:p∈oddFamily H) (h7:7≤p):p∈(lowerSevenFamily H).primes := by
  obtain ⟨hpr,_,hh⟩:=oddFamily_props H p hp
  change p∈(Nat.primesLE H).filter (fun p=>7≤p)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hh,hpr⟩,h7⟩

theorem odd_row_geometry (H B:ℕ) (e:ℕ→ℕ) (p:ℕ) (hp:p∈oddFamily H)
    (hlo:94*p^(e p+1)<100*B) (hhi:100*B<99*p^(e p+1)) (hB:1000≤B)
    (d:ℕ) (hd:d∈oddRow H e p):
    (B+4)/5<d ∧ d<B ∧ (Even d∨(p=3∧d=3^(e 3))∨(p=5∧d=5^(e 5))) ∧ p∣d ∧ (∀ q:ℕ,q.Prime→p<q→¬q∣d) := by
  by_cases h7:7≤p
  · have hF:=oddFamily_large H p hp h7
    have hd':d∈(lowerSevenFamily H).boundedRow p (e p):=by simpa [oddRow,h7] using hd
    have hg:=(lowerSevenFamily H).bounded_row_geometry B p (e p) hF hlo (by omega) hB d hd'
    exact ⟨hg.1,hg.2.1,Or.inl hg.2.2.1,(lowerSevenFamily H).bounded_carrier p (e p) d hd',hg.2.2.2⟩
  · have hs:=oddFamily_small H p hp h7
    have hd':d∈tinyRow p (e p):=by simpa [oddRow,h7] using hd
    have hg:=tiny_row_geometry B p (e p) hs hlo hhi hB d hd'
    refine ⟨hg.1,hg.2.1,?_,hg.2.2.2.1,hg.2.2.2.2⟩
    rcases hg.2.2.1 with he|he
    · exact Or.inl he
    · rcases hs with rfl|rfl
      · exact Or.inr (Or.inl ⟨rfl,he⟩)
      · exact Or.inr (Or.inr ⟨rfl,he⟩)

theorem odd_row_card (H p:ℕ) (e:ℕ→ℕ) (hp:p∈oddFamily H):
    (oddRow H e p).card≤max 3 (lowerSevenFamily H).cap * e p := by
  by_cases h7:7≤p
  · simp only [oddRow,if_pos h7]
    let F:=lowerSevenFamily H
    have hF:p∈F.primes:=oddFamily_large H p hp h7
    have hh:(F.boundedRow p (e p)).card≤F.cap*e p:=by
      unfold LowerMenuFamily.boundedRow
      apply Finset.card_biUnion_le.trans
      calc
        (∑ i∈Finset.range (e p),(F.boundedLayer p (e p) i).card)≤∑ _i∈Finset.range (e p),F.cap:=
          Finset.sum_le_sum (fun i hi=>F.bounded_layer_card p (e p) i hF)
        _=F.cap*e p:=by simp [Nat.mul_comm]
    exact hh.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · simp only [oddRow,if_neg h7]
    exact (tiny_row_card p (e p) (oddFamily_small H p hp h7)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))

theorem odd_row_lift (H B:ℕ) (e:ℕ→ℕ) (p:ℕ) (hp:p∈oddFamily H) (he:0<e p) (hpw:p^(e p)≤B)
    (hlo:94*p^(e p+1)<100*B) (hhi:100*B<99*p^(e p+1)) (hB:1000≤B) (N:ℤ):
    ∃ T⊆oddRow H e p,(p:ℤ)^(e p)∣N+∑ d∈T,((evenD B/d:ℕ):ℤ) := by
  by_cases h7:7≤p
  · simpa [oddRow,h7] using (lowerSevenFamily H).bounded_row_lift B p e (oddFamily_large H p hp h7) he hpw hlo (by omega) hB N
  · simpa [oddRow,h7] using tiny_row_lift B p (e p) (oddFamily_small H p hp h7) he hpw hlo hhi hB N

#print axioms odd_row_geometry
#print axioms odd_row_lift
end Erdos287.FreeLayerLift
