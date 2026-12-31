import CompactReflectionWrapBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem zmod_small_coefficients (p B W:ℕ) [Fact p.Prime] (c:ZMod p)
    (hc:c≠0) (hB:0 < B) (hBp:B < p) (hW:0 < W) (hcover:p≤B*W):
    ∃ a:ℤ, ∃ b:ℕ, a≠0 ∧ a.natAbs < W ∧ 0 < b ∧ b≤B ∧
      (a:ZMod p)=(b:ZMod p)*c := by
  classical
  let r:ℕ→ℕ:=fun q=>((q:ZMod p)*c).val
  let f:ℕ→ℕ:=fun q=>r q/W
  have hmap:Set.MapsTo f (↑(Finset.range (B+1)):Set ℕ) (↑(Finset.range B):Set ℕ):=by
    intro q hq
    apply Finset.mem_range.mpr
    change r q/W < B
    exact (Nat.div_lt_iff_lt_mul hW).mpr (by
      have hr:r q < p:=ZMod.val_lt _
      simpa [Nat.mul_comm] using hr.trans_le hcover)
  obtain ⟨x,hx,y,hy,hne,he⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Finset.range B).card < (Finset.range (B+1)).card by simp) hmap
  have hxx:x≤B:=by simpa using Finset.mem_range.mp hx
  have hyy:y≤B:=by simpa using Finset.mem_range.mp hy
  have step (u v:ℕ) (hu:u≤B) (hv:v≤B) (huv:u < v) (he:f u=f v):
      ∃ a:ℤ, ∃ b:ℕ, a≠0 ∧ a.natAbs < W ∧ 0 < b ∧ b≤B ∧
        (a:ZMod p)=(b:ZMod p)*c := by
    let a:ℤ:=(r v:ℤ)-r u
    let b:=v-u
    have hb:0 < b:=by dsimp [b]; omega
    have hbB:b≤B:=by dsimp [b]; omega
    have hbound:a.natAbs < W:=by
      have h1:=Nat.div_add_mod (r u) W
      have h2:=Nat.div_add_mod (r v) W
      have h3:=Nat.mod_lt (r u) hW
      have h4:=Nat.mod_lt (r v) hW
      change r u/W=r v/W at he
      rw [he] at h1
      dsimp [a]
      omega
    have hcast:(a:ZMod p)=(b:ZMod p)*c:=by
      dsimp [a,b]
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      dsimp [r]
      rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Nat.cast_sub huv.le]
      ring
    have hbunit:(b:ZMod p)≠0:=by
      intro h
      have hh: p∣b:=(ZMod.natCast_eq_zero_iff b p).mp h
      exact (not_le_of_gt (hbB.trans_lt hBp)) (Nat.le_of_dvd hb hh)
    have ha:a≠0:=by
      intro haz
      rw [haz,Int.cast_zero] at hcast
      exact (mul_ne_zero hbunit hc) hcast.symm
    exact ⟨a,b,ha,hbound,hb,hbB,hcast⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact step x y hxx hyy h he
  · exact step y x hyy hxx h he.symm

#print axioms zmod_small_coefficients
end Erdos287
