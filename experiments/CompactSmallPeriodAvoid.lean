import CompactSmallPeriodAnchor
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H L V:ℕ} {e:ℕ→ℕ}

theorem avoids_anchors_small_period (F:AdaptedMenuFamily H L V e (anchorSet e)) (B p:ℕ) (hp:p∈oddFamily H) (hL:0<L)
    (h3:3∈oddFamily H) (h5:5∈oddFamily H)
    (hlo:∀ p∈oddFamily H,94*p^(e p+1)<100*B) (hhi:∀ p∈oddFamily H,100*B<99*p^(e p+1))
    (hB:1000≤B) (hpos:∀ p∈oddFamily H,0<e p)
    (hper3:12∣e 3+1) (hper5:12∣e 5+1)
    (hperq3:∀ q∈oddFamily H,q-1∣e 3+1) (hperq5:∀ q∈oddFamily H,q-1∣e 5+1)
    (d:ℕ) (hd:d∈F.row p):d∉anchorSet e := by
  obtain ⟨i,hi,hdi⟩:=Finset.mem_biUnion.mp hd
  have hi':=Finset.mem_range.mp hi
  obtain ⟨h1,h2,hpar,hpd,hval,hnd,havoid⟩:=F.layer_geometry B p i hp hi' (hlo p hp) (hhi p hp) hB d hdi
  by_cases h:i+1>L
  · exact havoid h
  · have hM:F.menu p i=shallowMenu H p (i+1):=(F.props p hp i hi').2.2.2 (by omega)
    have hOld:d∈oddRow H e p:=by
      obtain ⟨k,hk,hke⟩:=Finset.mem_image.mp hdi
      rw [hM] at hk
      by_cases h7:7≤p
      · rw [oddRow,if_pos h7]
        apply Finset.mem_biUnion.mpr
        refine ⟨i,hi,Finset.mem_image.mpr ⟨k,?_,hke⟩⟩
        simpa [shallowMenu,h7] using hk
      · rw [oddRow,if_neg h7]
        apply Finset.mem_biUnion.mpr
        refine ⟨i,hi,Finset.mem_image.mpr ⟨k,?_,hke⟩⟩
        simpa [shallowMenu,h7] using hk
    exact old_row_avoids_anchors_small_period H B p e hp h3 h5 hlo hhi hB hpos hper3 hper5 hperq3 hperq5 d hOld hpd
#print axioms avoids_anchors_small_period
end Erdos287.FreeLayerLift.AdaptedMenuFamily
