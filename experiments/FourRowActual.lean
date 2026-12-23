module
public import FourRowArithmetic
public import RowPropagationActual
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- A single fixed set of four modular rows applies over a rectangle
of endpoint choices. -/
theorem four_row_endpoint_rectangle (xs : List Nat) (A U : Nat)
    (hA : 160≤A ∧ A≤177) (hU : 517≤U ∧ U≤529)
    (hs : xs.Sublist (List.range' A (U-A+1)))
    (hpos : ∀ d∈xs,0<d)
    (hgap : ∀ n : Nat,A≤n → n<U → n∈xs ∨ n+1∈xs) :
    numer xs ≠ denom xs := by
  intro he
  let b : Nat→Bool := fun n => if A≤n ∧ n≤U then decide (n∈xs) else true
  have hb (n : Nat) (hn1 : A≤n) (hn2 : n≤U) : b n=true ↔ n∈xs := by simp [b,hn1,hn2]
  have hg : ∀ n,b n=true ∨ b (n+1)=true := by
    intro n
    by_cases h : A≤n ∧ n<U
    · rcases hgap n h.1 h.2 with ha|ha
      · exact Or.inl ((hb n h.1 (by omega)).mpr ha)
      · exact Or.inr ((hb (n+1) (by omega) (by omega)).mpr ha)
    · by_cases hn : n<A
      · left; simp [b,show ¬A≤n by omega]
      · right;simp [b,show ¬n+1≤U by omega]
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
  -- Using a common superinterval [160,529] keeps all four row covers.
  have hdom : (List.range' A (U-A+1)).Sublist (List.range' 160 370) := by
    have hh : List.range' A (U-A+1) =
        ((List.range' 160 370).drop (A-160)).take (U-A+1) := by
      rw [List.drop_range', List.take_range'_of_length_ge (by omega)]
      congr 1 <;> omega
    rw [hh]
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hsuper := hs.trans hdom
  have sub47 := (hsuper.filter (fun d=>decide (47^1∣d))).map (fun d=>d/(47^1))
  rw [show ((List.range' 160 370).filter (fun d=>decide (47^1∣d))).map (fun d=>d/(47^1))=[4,5,6,7,8,9,10,11] by decide +kernel] at sub47
  have p47 : ∀ r : Nat,r∣47 → 1<r → r<47 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 47 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh47 := top_layer_membership_sum 47 0 27720 xs [4,5,6,7,8,9,10,11] (by decide) p47 hpos he (by decide) sub47 (by decide)
  have sub53 := (hsuper.filter (fun d=>decide (53^1∣d))).map (fun d=>d/(53^1))
  rw [show ((List.range' 160 370).filter (fun d=>decide (53^1∣d))).map (fun d=>d/(53^1))=[4,5,6,7,8,9] by decide +kernel] at sub53
  have p53 : ∀ r : Nat,r∣53 → 1<r → r<53 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 53 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh53 := top_layer_membership_sum 53 0 2520 xs [4,5,6,7,8,9] (by decide) p53 hpos he (by decide) sub53 (by decide)
  have sub59 := (hsuper.filter (fun d=>decide (59^1∣d))).map (fun d=>d/(59^1))
  rw [show ((List.range' 160 370).filter (fun d=>decide (59^1∣d))).map (fun d=>d/(59^1))=[3,4,5,6,7,8] by decide +kernel] at sub59
  have p59 : ∀ r : Nat,r∣59 → 1<r → r<59 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 59 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh59 := top_layer_membership_sum 59 0 840 xs [3,4,5,6,7,8] (by decide) p59 hpos he (by decide) sub59 (by decide)
  have sub67 := (hsuper.filter (fun d=>decide (67^1∣d))).map (fun d=>d/(67^1))
  rw [show ((List.range' 160 370).filter (fun d=>decide (67^1∣d))).map (fun d=>d/(67^1))=[3,4,5,6,7] by decide +kernel] at sub67
  have p67 : ∀ r : Nat,r∣67 → 1<r → r<67 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 67 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh67 := top_layer_membership_sum 67 0 420 xs [3,4,5,6,7] (by decide) p67 hpos he (by decide) sub67 (by decide)
  apply four_row_weight_conflict b _ _ _ _ hg
  · have hbs : ∀ n : Nat, 177≤n → n≤517 → b n=decide (n∈xs) := by
      intro n h1 h2; simp [b,show A≤n by omega,show n≤U by omega]
    simp only [hbs 188 (by decide) (by decide), hbs 235 (by decide) (by decide), hbs 282 (by decide) (by decide), hbs 329 (by decide) (by decide), hbs 376 (by decide) (by decide), hbs 423 (by decide) (by decide), hbs 470 (by decide) (by decide), hbs 517 (by decide) (by decide)]
    simpa [rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh47
  · have hbs : ∀ n : Nat, 177≤n → n≤517 → b n=decide (n∈xs) := by
      intro n h1 h2; simp [b,show A≤n by omega,show n≤U by omega]
    simp only [hbs 212 (by decide) (by decide), hbs 265 (by decide) (by decide), hbs 318 (by decide) (by decide), hbs 371 (by decide) (by decide), hbs 424 (by decide) (by decide), hbs 477 (by decide) (by decide)]
    simpa [rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh53
  · have hbs : ∀ n : Nat, 177≤n → n≤517 → b n=decide (n∈xs) := by
      intro n h1 h2; simp [b,show A≤n by omega,show n≤U by omega]
    simp only [hbs 177 (by decide) (by decide), hbs 236 (by decide) (by decide), hbs 295 (by decide) (by decide), hbs 354 (by decide) (by decide), hbs 413 (by decide) (by decide), hbs 472 (by decide) (by decide)]
    simpa [rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh59
  · have hbs : ∀ n : Nat, 177≤n → n≤517 → b n=decide (n∈xs) := by
      intro n h1 h2; simp [b,show A≤n by omega,show n≤U by omega]
    simp only [hbs 201 (by decide) (by decide), hbs 268 (by decide) (by decide), hbs 335 (by decide) (by decide), hbs 402 (by decide) (by decide), hbs 469 (by decide) (by decide)]
    simpa [rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh67
#print axioms four_row_endpoint_rectangle
end Erdos287
