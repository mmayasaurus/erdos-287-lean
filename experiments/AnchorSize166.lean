module
public import AnchorSizeDual
public import AnchorSparseCertificate
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor_size_24_166 (ys : List Nat) (h : Counterexample (24::ys))
    (hmax : ∀ d∈24::ys,d≤166) (hm : (24::ys).getLast (by simp)=166) : False := by
  let xs := 24::ys
  have hb : 166∈xs := hm ▸ List.getLast_mem (by simp [xs])
  obtain ⟨h121,h125,h128⟩ := anchor168_omissions xs h (fun d hd=>(hmax d hd).trans (by decide))
  have hg := h.2.2.1
  have hforce (n : Nat) (hn : n∉xs) (hl : 24<n-1) (hu : n+1<166) :
      n-1∈xs ∧ n+1∈xs :=
    interior_omission_forces_neighbors xs n (by omega) hg hn ⟨24,by simp [xs],hl⟩ ⟨166,hb,hu⟩
  have h1 := hforce 121 h121 (by decide) (by decide)
  have h2 := hforce 125 h125 (by decide) (by decide)
  have h3 := hforce 128 h128 (by decide) (by decide)
  have hp : ∀ d∈xs,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he : unitSum xs=1 := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hs : ∀ d∈[24,120,122,124,126,127,129,166],d∈xs := by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [xs]
    · exact h1.1
    · exact h1.2
    · exact h2.1
    · exact h2.2
    · exact h3.1
    · exact h3.2
    · exact hb
  let CsU : List ℚ := [(-664647849744695154092423:ℚ)/587315888774377678843200, (-97:ℚ)/3050, (-99:ℚ)/3100, (-101:ℚ)/3150, (-102:ℚ)/3175, (-104:ℚ)/3225, (-150022533149819303857463:ℚ)/237787038306456363410400]
  let CsL : List ℚ := [(291101323402292132064121:ℚ)/587315888774377678843200, (21:ℚ)/10004, (5:ℚ)/2542, (19:ℚ)/10332, (37:ℚ)/20828, (35:ℚ)/21156, (762767670783730020390159922000093:ℚ)/61537342222289846543091296811331356]
  have hv : ∀ x∈[121,125,128],x∉xs := by
    intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact h121
    · exact h125
    · exact h128
  have hU : chainDual true (1/25) [121,125,128] [24,120,122,124,126,127,129,166] CsU := by
    simp only [CsU,chainDual,segmentDual,ite_true,ite_false,Bool.false_eq_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | (left; decide +kernel) | (right; intro k; fin_cases k <;> decide +kernel)
  have hL : chainDual false (1/164) [121,125,128] [24,120,122,124,126,127,129,166] CsL := by
    simp only [CsL,chainDual,segmentDual,ite_true,ite_false,Bool.false_eq_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | (left; decide +kernel) | (right; intro k; fin_cases k <;> decide +kernel)
  have hupper := anchor_chain_dual true (1/25) [121,125,128] 24 166
    [120,122,124,126,127,129,166] ys CsU (by decide) (by decide) hs hp hg (by decide) hm hU hv
  have hlower := anchor_chain_dual false (1/164) [121,125,128] 24 166
    [120,122,124,126,127,129,166] ys CsL (by decide) (by decide) hs hp hg (by decide) hm hL hv
  have he' : unitSum ys=1-1/24 := by
    change unitSum (24::ys)=1 at he
    rw [unitSum_cons_explicit] at he
    norm_num at he ⊢
    linarith
  simp only [massAdjust,↓reduceIte,Bool.false_eq_true] at hupper hlower
  rw [he'] at hupper hlower
  have hUc : 1/24+CsU.sum+(72:ℚ)/25<1 := by decide +kernel
  have hLc : 1<1/24+CsL.sum+(73:ℚ)/164 := by decide +kernel
  by_cases hk : ys.length≤72
  · have hk' : (ys.length:ℚ)≤72 := by exact_mod_cast hk
    linarith
  · have hk' : (73:ℚ)≤ys.length := by exact_mod_cast (show 73≤ys.length by omega)
    linarith
#print axioms anchor_size_24_166
end Erdos287
