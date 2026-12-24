module
public import IntervalFamilyBridge
public import CompactMultiForced
public import RowPropagationActual
@[expose] public section
namespace Erdos287
def quotientRow (xs : List Nat) (H : Nat) : List Nat :=
  (xs.filter (fun d=>decide (H∣d))).map (fun d=>d/H)

theorem quotientRow_mem (xs : List Nat) (H c : Nat) (hH : 0<H) :
    c∈quotientRow xs H ↔ H*c∈xs := by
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

theorem quotientRow_ordered (xs : List Nat) (H : Nat) (hH : 0<H)
    (hg : smallGaps xs) : (quotientRow xs H).Pairwise (· < ·) := by
  unfold quotientRow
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

/-- Uniform row extraction: no enumerated list of full denominators is needed. -/
theorem quotientRow_sublist (xs : List Nat) (H a n : Nat) (hH : 0<H)
    (hg : smallGaps xs) (hlo : ∀ d∈xs,a*H≤d) (hhi : ∀ d∈xs,d<(a+n)*H) :
    (quotientRow xs H).Sublist (List.range' a n) := by
  have ho := quotientRow_ordered xs H hH hg
  apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
  · apply List.subperm_of_subset ho.nodup
    intro c hc
    have hd := (quotientRow_mem xs H c hH).mp hc
    have h1 := hlo _ hd
    have h2 := hhi _ hd
    rw [Nat.mul_comm H c] at h1 h2
    exact List.mem_range'_1.mpr ⟨Nat.le_of_mul_le_mul_right h1 hH,Nat.lt_of_mul_lt_mul_right h2⟩
  · exact ho.imp (fun h=>Nat.le_of_lt h)
  · exact List.pairwise_le_range' _

/-- A single cofactor table certifies a mass restriction at arbitrary scale,
including multiple simultaneously required multiples. -/
theorem uniform_marked_row_budget (xs : List Nat) (p t a n A U : Nat)
    (hp : p.Prime) (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,a*p^(t+1)≤d)
    (hhi : ∀ d∈xs,d<(a+n)*p^(t+1))
    (hweight : ∀ c∈List.range' a n,c∣A)
    (mark : Nat→Bool)
    (hreq : ∀ c∈List.range' a n,mark c=true → p^(t+1)*c∈xs)
    (ht : (compactList p ((List.range' a n).map (fun c=>(A/c,mark c))))[0]?.getD none=some U) :
    ((quotientRow xs (p^(t+1))).map (fun c=>A/c)).sum≤U := by
  let H := p^(t+1)
  have hH : 0<H := Nat.pow_pos hp.pos
  have hs := quotientRow_sublist xs H a n hH hg hlo hhi
  have hprime : ∀ r,r∣p → 1<r → r<p → False := by
    intro r hr h1 h2
    rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega
  have hc := top_layer_congruence p t A xs hp.one_lt hprime hpos he (by
    intro d hd hv
    apply hweight
    apply hs.subset
    exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs H).map (fun c=>A/c)).sum%p=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def,H] using hc
  exact compact_list_multi_bound p hp.pos _ _ _ mark U hs (List.nodup_range')
    (fun c hc h=> (quotientRow_mem xs H c hH).mpr (hreq c hc h)) hm ht
#print axioms uniform_marked_row_budget
end Erdos287
