module
public import RowPatternArithmetic
public import CofactorResidue
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287
/-- Clearing modular weights by membership in a finite reference row
is equivalent to summing the selected sublist. -/
theorem mem_weight_sum_eq (xs : List Nat) (cs : List Nat) (w : Nat→Nat)
    (hn : xs.Nodup) (hsub : xs.Sublist cs) (hc : cs.Nodup) :
    (xs.map w).sum = (cs.map (fun d => if d∈xs then w d else 0)).sum := by
  induction hsub with
  | slnil => simp
  | @cons l r a h ih =>
    have hnot : a∉l := fun hm => (List.nodup_cons.mp hc).1 (h.subset hm)
    simp only [List.map_cons,List.sum_cons]
    rw [if_neg hnot, Nat.zero_add]
    exact ih hn (List.nodup_cons.mp hc).2
  | @cons_cons l r a h ih =>
    have hcn := (List.nodup_cons.mp hc).1
    simp only [List.map_cons,List.sum_cons, List.mem_cons, true_or, if_pos]
    congr 1
    rw [ih (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hc).2]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    have hne : d≠a := fun e => hcn (e ▸ hd)
    simp [hne]

#print axioms mem_weight_sum_eq
end Erdos287

namespace Erdos287
/-- Convert the top-layer sum to a sum over a fixed cofactor row.
The explicit sublist certificate is the only geometric assumption. -/
theorem top_layer_membership_sum (p t A : Nat) (xs cs : List Nat)
    (hp : 1<p) (prime : ∀ r,r∣p → 1<r → r<p → False)
    (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hcs : cs.Nodup)
    (hsub : (((xs.filter (fun d => decide (p^(t+1)∣d))).map
      (fun d => d/(p^(t+1))))).Sublist cs)
    (hweight : ∀ c∈cs,c∣A) :
    p∣(cs.map (fun c => if c∈((xs.filter (fun d=>decide (p^(t+1)∣d))).map
      (fun d=>d/(p^(t+1)))) then A/c else 0)).sum := by
  let ks := (xs.filter (fun d=>decide (p^(t+1)∣d))).map (fun d=>d/(p^(t+1)))
  have hks : ks.Nodup := hcs.sublist hsub
  have hd : ∀ d∈xs,p^(t+1)∣d → d/(p^(t+1))∣A := by
    intro d hm hv
    apply hweight
    exact hsub.subset (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hm,decide_eq_true hv⟩,rfl⟩)
  have h := top_layer_congruence p t A xs hp prime hpos he hd
  have h' : p∣(ks.map (fun c=>A/c)).sum := by simpa only [ks,List.map_map,Function.comp_def] using h
  rw [mem_weight_sum_eq ks cs (fun c=>A/c) hks hsub hcs] at h'
  exact h'

#print axioms top_layer_membership_sum
end Erdos287

namespace Erdos287
/-- A full list whose selected rows are embedded in the three
reference cofactor rows is incompatible with exact unit sum and
the no-adjacent-omissions rule in [17,100]. -/
theorem actual_three_row_conflict (xs : List Nat)
    (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hgap : ∀ n : Nat, 17≤n → n<100 → n∈xs ∨ n+1∈xs)
    (h2 : (((xs.filter (fun d => decide (2^6∣d))).map (fun d=>d/(2^6)))).Sublist [1])
    (h17 : (((xs.filter (fun d => decide (17^1∣d))).map (fun d=>d/(17^1)))).Sublist [1,2,3,4,5])
    (h13 : (((xs.filter (fun d => decide (13^1∣d))).map (fun d=>d/(13^1)))).Sublist [2,3,4,5,6,7]) :
    False := by
  let b : Nat→Bool := fun n=> if 17≤n ∧ n≤100 then decide (n∈xs) else true
  have hb (n : Nat) (hn1 : 17≤n) (hn2 : n≤100) : b n=true ↔ n∈xs := by simp [b,hn1,hn2]
  have hg : ∀ n,b n=true ∨ b (n+1)=true := by
    intro n
    by_cases h : 17≤n ∧ n<100
    · rcases hgap n h.1 h.2 with ha|ha
      · exact Or.inl ((hb n h.1 (by omega)).mpr ha)
      · exact Or.inr ((hb (n+1) (by omega) (by omega)).mpr ha)
    · by_cases hn : n<17
      · left; simp [b,show ¬17≤n by omega]
      · right;simp [b,show ¬n+1≤100 by omega]
  have rowMem (q c : Nat) (hq : 0<q) :
      c∈((xs.filter (fun d=>decide (q∣d))).map (fun d=>d/q)) ↔ q*c∈xs := by
    constructor
    · intro hm
      obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
      obtain ⟨hm,hdiv⟩ := List.mem_filter.mp hd
      have hh : q∣d := of_decide_eq_true hdiv
      have hprod := Nat.div_mul_cancel hh
      rw [heq,Nat.mul_comm] at hprod
      exact hprod ▸ hm
    · intro hm
      refine List.mem_map.mpr ⟨q*c, List.mem_filter.mpr ⟨hm,decide_eq_true (dvd_mul_right q c)⟩,?_⟩
      exact Nat.mul_div_cancel_left c hq
  have hh2 := top_layer_membership_sum 2 5 1 xs [1] (by decide) (by omega) hpos he (by decide) h2 (by decide)
  have p17 : ∀ r : Nat,r∣17 → 1<r → r<17 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 17 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have p13 : ∀ r : Nat,r∣13 → 1<r → r<13 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 13 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh17 := top_layer_membership_sum 17 0 60 xs [1,2,3,4,5] (by decide) p17 hpos he (by decide) h17 (by decide)
  have hh13 := top_layer_membership_sum 13 0 420 xs [2,3,4,5,6,7] (by decide) p13 hpos he (by decide) h13 (by decide)
  apply three_row_weight_contradiction b _ _ _ hg
  · simpa [b, rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] using hh2
  · simpa [b, rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh17
  · simpa [b, rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh13

#print axioms actual_three_row_conflict
end Erdos287

namespace Erdos287
/-- End-to-end exclusion of the interval [17,100] by only the
2-,13-,17-prime rows. No primality certificates above 17 are used. -/
theorem actual_three_row_17_100 (xs : List Nat)
    (hs : xs.Sublist (List.range' 17 84))
    (hpos : ∀ d∈xs,0<d)
    (hgap : ∀ n : Nat,17≤n → n<100 → n∈xs ∨ n+1∈xs) :
    numer xs ≠ denom xs := by
  intro he
  have h2 := (hs.filter (fun d=>decide (2^6∣d))).map (fun d=>d/(2^6))
  have h17 := (hs.filter (fun d=>decide (17^1∣d))).map (fun d=>d/(17^1))
  have h13 := (hs.filter (fun d=>decide (13^1∣d))).map (fun d=>d/(13^1))
  rw [show ((List.range' 17 84).filter (fun d=>decide (2^6∣d))).map (fun d=>d/(2^6))=[1] by decide +kernel] at h2
  rw [show ((List.range' 17 84).filter (fun d=>decide (17^1∣d))).map (fun d=>d/(17^1))=[1,2,3,4,5] by decide +kernel] at h17
  rw [show ((List.range' 17 84).filter (fun d=>decide (13^1∣d))).map (fun d=>d/(13^1))=[2,3,4,5,6,7] by decide +kernel] at h13
  exact actual_three_row_conflict xs hpos he hgap h2 h17 h13

#print axioms actual_three_row_17_100
end Erdos287
