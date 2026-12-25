module
public import AnchorChainInput
public import CofactorResidue
public import Mathlib.Data.List.Sort
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

def anchorQuotientRow (xs : List Nat) (H : Nat) : List Nat :=
  (xs.filter (fun d=>decide (H∣d))).map (fun d=>d/H)

theorem anchorQuotientRow_mem (xs : List Nat) (H c : Nat) (hH : 0<H) :
    c∈anchorQuotientRow xs H ↔ H*c∈xs := by
  constructor
  · intro hm
    obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
    obtain ⟨hm,hdiv⟩ := List.mem_filter.mp hd
    have hh : H∣d := of_decide_eq_true hdiv
    have hprod := Nat.div_mul_cancel hh
    rw [heq,Nat.mul_comm] at hprod
    exact hprod ▸ hm
  · intro hm
    refine List.mem_map.mpr ⟨H*c,List.mem_filter.mpr ⟨hm,decide_eq_true (dvd_mul_right H c)⟩,?_⟩
    exact Nat.mul_div_cancel_left c hH

theorem anchorQuotientRow_ordered (xs : List Nat) (H : Nat) (hH : 0<H)
    (hg : smallGaps xs) : (anchorQuotientRow xs H).Pairwise (· < ·) := by
  unfold anchorQuotientRow
  apply List.pairwise_map.mpr
  have ho := (smallGaps_ordered xs hg).filter (fun d=>decide (H∣d))
  apply ho.imp_of_mem
  intro a b ha hb hab
  have hda : H∣a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hdb : H∣b := of_decide_eq_true (List.mem_filter.mp hb).2
  have h1 := Nat.div_mul_cancel hda
  have h2 := Nat.div_mul_cancel hdb
  by_contra hn
  have ht := Nat.mul_le_mul_right H (Nat.le_of_not_gt hn)
  rw [h1,h2] at ht
  omega


theorem row137_nonempty_full : ∀ cs∈choices [1,2,3,4,5],
    5∈cs → 137∣(cs.map (fun c=>60/c)).sum → cs=[1,2,3,4,5] := by
  decide +kernel

theorem row137_forced_anchors (xs : List Nat)
    (hp : ∀ d∈xs,0<d) (hg : smallGaps xs) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,94≤d) (hhi : ∀ d∈xs,d≤685) (hb : 685∈xs) :
    137∈xs∧274∈xs∧411∈xs∧548∈xs := by
  let r := anchorQuotientRow xs 137
  have hs : r.Sublist [1,2,3,4,5] := by
    have ho := anchorQuotientRow_ordered xs 137 (by decide) hg
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset ho.nodup
      intro c hc
      have hd := (anchorQuotientRow_mem xs 137 c (by decide)).mp hc
      have h1:=hlo _ hd
      have h2:=hhi _ hd
      have h3 : 1≤c := by omega
      have h4 : c≤5 := by omega
      interval_cases c <;> decide
    · exact ho.imp (fun h=>Nat.le_of_lt h)
    · decide
  have hm : 5∈r := (anchorQuotientRow_mem xs 137 5 (by decide)).mpr hb
  have hc : 137∣(r.map (fun c=>60/c)).sum := by
    have ht := top_layer_congruence 137 0 60 xs (by decide)
      (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 137)).mp hr with e|e <;> omega) hp he (by
        intro d hd hv
        have hm : d/137∈r := by
          apply (anchorQuotientRow_mem xs 137 (d/137) (by decide)).mpr
          rw [Nat.mul_comm,Nat.div_mul_cancel (by simpa using hv)]
          exact hd
        have hs' := hs.subset hm
        have hh : ∀ c∈([1,2,3,4,5]:List Nat),c∣60 := by decide
        simpa using hh _ hs')
    simpa [r,anchorQuotientRow,List.map_map,Function.comp_def] using ht
  have hf := row137_nonempty_full r (mem_choices_of_sublist hs) hm hc
  have hmem (c : Nat) (hh : c∈([1,2,3,4,5]:List Nat)) : 137*c∈xs := by
    apply (anchorQuotientRow_mem xs 137 c (by decide)).mp
    change c∈r
    rwa [hf]
  exact ⟨hmem 1 (by decide),hmem 2 (by decide),hmem 3 (by decide),hmem 4 (by decide)⟩

theorem row137_anchor_mass : (1:ℚ)/94+anchorChainExtra [94,137,274,411,548,685]>1 := by decide +kernel

theorem row137_interval_exclusion (ys : List Nat)
    (h : Counterexample (94::ys)) (hlo : ∀ d∈94::ys,94≤d)
    (hhi : ∀ d∈94::ys,d≤685) (hb : 685∈94::ys) : False := by
  have hp : ∀ d∈94::ys,0<d := fun d hd=>by have := hlo d hd; omega
  obtain ⟨h1,h2,h3,h4⟩:=row137_forced_anchors (94::ys) hp h.2.2.1 h.2.2.2 hlo hhi hb
  apply anchor_chain_exclusion 94 [137,274,411,548,685] ys (by decide) (by decide) _ hp h.2.2.1 _ row137_anchor_mass
  · intro d hd
    simp at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | simp
  · exact (unitSum_one_iff _ hp).mpr h.2.2.2

#print axioms row137_forced_anchors
#print axioms row137_interval_exclusion
end Erdos287
