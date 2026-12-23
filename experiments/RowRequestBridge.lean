module
public import CofactorCoverage
public import RequestBitset
public import CofactorResidue
@[expose] public section
namespace Erdos287
/-- Given a reference cofactor row and a failed bitset request, no
exact unit sum can contain all the requested denominators. -/
theorem forbidden_row_request (p A : Nat) (xs cs req : List Nat)
    (hp : 1<p) (prime : ∀ r,r∣p → 1<r → r<p → False)
    (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hcs : cs.Nodup)
    (hsub : ((xs.filter (fun d=>decide (p∣d))).map (fun d=>d/p)).Sublist cs)
    (hweight : ∀ c∈cs,c∣A)
    (hreq : ∀ c∈req,p*c∈xs)
    (hcheck : (requestBits p A req cs).testBit 0=false) : False := by
  let ks := (xs.filter (fun d=>decide (p∣d))).map (fun d=>d/p)
  have hsub' : ks.Sublist cs := hsub
  have hd : ∀ d∈xs,p^(0+1)∣d → d/(p^(0+1))∣A := by
    intro d hm hv
    simp only [Nat.zero_add,Nat.pow_one] at hv ⊢
    apply hweight
    exact hsub'.subset (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hm,decide_eq_true hv⟩,rfl⟩)
  have hh := top_layer_congruence p 0 A xs hp prime hpos he hd
  have hsum : p∣(ks.map (fun c=>A/c)).sum := by
    simpa only [ks,List.map_map,Function.comp_def,Nat.zero_add,Nat.pow_one] using hh
  have hreq' : ∀ r∈req,r∈cs → r∈ks := by
    intro r hr _
    apply List.mem_map.mpr
    exact ⟨p*r,List.mem_filter.mpr ⟨hreq r hr,decide_eq_true (show p ∣ p*r from ⟨r,rfl⟩)⟩,Nat.mul_div_cancel_left r (by omega)⟩
  have hbit := requestBits_complete p A (by omega) req cs ks hcs hsub' hreq'
  rw [Nat.mod_eq_zero_of_dvd hsum,hcheck] at hbit
  contradiction
#print axioms forbidden_row_request
end Erdos287

namespace Erdos287
/-- A row's selected cofactor list is covered by an explicitly verified
cofactor interval, without enumerating all denominators of the main interval. -/
theorem bounded_row_sublist (p A U : Nat) (xs cs : List Nat)
    (hp : 0<p) (horder : xs.Pairwise (· < ·))
    (hbound : ∀ d∈xs,A≤d ∧ d≤U)
    (hcs : cs.Pairwise (· < ·))
    (hc : ∀ k, A≤p*k → p*k≤U → k∈cs) :
    ((xs.filter (fun d=>decide (p∣d))).map (fun d=>d/p)).Sublist cs := by
  apply sorted_subset_sublist
  · apply List.pairwise_map.mpr
    have hf := List.Pairwise.filter (fun d=>decide (p∣d)) horder
    apply hf.imp_of_mem
    intro a b ha hb hab
    have had : p∣a := of_decide_eq_true (List.mem_filter.mp ha).2
    have hbd : p∣b := of_decide_eq_true (List.mem_filter.mp hb).2
    apply Nat.lt_of_not_ge
    intro h
    have hh := Nat.mul_le_mul_right p h
    rw [Nat.div_mul_cancel hbd, Nat.div_mul_cancel had] at hh
    omega
  · exact hcs
  · intro k hk
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hd
    have he := Nat.div_mul_cancel (of_decide_eq_true hv)
    rw [Nat.mul_comm] at he
    apply hc
    · rw [he]; exact (hbound d hm).1
    · rw [he]; exact (hbound d hm).2
#print axioms bounded_row_sublist
end Erdos287
