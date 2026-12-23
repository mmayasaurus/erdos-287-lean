module
public import ReusableModCount
public import CountPrecisionBudget
@[expose] public section
namespace Erdos287
theorem addDigits_sum (xs ys : List Nat) :
    (addDigits xs ys).sum=xs.sum+ys.sum := by
  induction xs generalizing ys with
  | nil => simp [addDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addDigits]
    | cons y ys => simp only [addDigits,List.sum_cons,ih]; omega
theorem vectorCounts_sum (p : Nat) (ws : List Nat) :
    (vectorCounts p ws).sum=2^ws.length := by
  induction ws with
  | nil => simp [vectorCounts]
  | cons w ws ih =>
    rw [vectorCounts,addDigits_sum]
    have h : ((vectorCounts p ws).drop (p-w%p) ++ (vectorCounts p ws).take (p-w%p)).sum =
        (vectorCounts p ws).sum := by
      rw [List.sum_append,Nat.add_comm,←List.sum_append,List.take_append_drop]
    rw [h,ih,List.length_cons,Nat.pow_succ]
    omega
theorem modVectorCounts_map (p b : Nat) (hp : 0<p) (ws : List Nat) :
    modVectorCounts p b ws=(vectorCounts p ws).map (·%2^b) := by
  apply List.ext_getElem?
  intro r
  have h1 := modVectorCounts_length p b hp ws
  have h2 := vectorCounts_length p hp ws
  by_cases hr : r<p
  · have ht1 : r<(modVectorCounts p b ws).length := by omega
    have ht2 : r<((vectorCounts p ws).map (·%2^b)).length := by simp; omega
    have he := modVectorCounts_correct p b hp ws r hr
    rw [modMultiplicities_correct,←vectorCounts_correct p hp ws r hr,←map_getD_mod] at he
    rw [List.getElem?_eq_getElem ht1,List.getElem?_eq_getElem ht2] at he ⊢
    simpa using he
  · have h3 : (modVectorCounts p b ws)[r]?=none := List.getElem?_eq_none (by omega)
    have h4 : ((vectorCounts p ws).map (·%2^b))[r]?=none := List.getElem?_eq_none (by simp;omega)
    rw [h3,h4]
theorem adaptive_vector_exact (p b : Nat) (hp : 0<p) (ws : List Nat)
    (h : (modVectorCounts p b ws).sum=2^ws.length) :
    modVectorCounts p b ws=vectorCounts p ws := by
  rw [modVectorCounts_map p b hp ws] at h ⊢
  have hz : (vectorCounts p ws).sum=((vectorCounts p ws).map (·%2^b)).sum := by
    rw [vectorCounts_sum,h]
  have he := all_exact_of_budget_zero (2^b) (vectorCounts p ws) hz
  have hf : ∀ ys : List Nat, (∀ x∈ys, x=x%2^b) → ys.map (·%2^b)=ys := by
    intro ys hy
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [←hy y (by simp),ih (fun x hx=>hy x (by simp [hx]))]
  exact hf _ he
#print axioms adaptive_vector_exact
end Erdos287
namespace Erdos287
/-- Operational test: sum the digits of the packed low-bit counter
rather than compute the exact exponential-size individual counts. -/
def packedDigitSum (p b a : Nat) : Nat :=
    ((List.range p).map (fun i => (a>>>((b+1)*i)) &&& (2^(b+1)-1))).sum
theorem packedDigitSum_correct (p b : Nat) (hp : 0<p) (ws : List Nat) :
    packedDigitSum p b (modCountPackedAux p b (digitMask b p) ws) =
      (modVectorCounts p b ws).sum := by
  rw [packedDigitSum,modCountPackedAux_eq,modCountPacked_vector p b hp ws]
  have hL := modVectorCounts_length p b hp ws
  have h : ((List.range p).map (fun i=>
      (packDigits (2^(b+1)) (modVectorCounts p b ws)>>>((b+1)*i)) &&& (2^(b+1)-1)))=
      modVectorCounts p b ws := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i<p
    · have hm : i<((List.range p).map (fun i=>
          (packDigits (2^(b+1)) (modVectorCounts p b ws)>>>((b+1)*i)) &&& (2^(b+1)-1))).length := by simp; exact hi
      rw [List.getElem?_eq_getElem hm,List.getElem?_eq_getElem (by omega : i<(modVectorCounts p b ws).length)]
      simp only [List.getElem_map,List.getElem_range]
      rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul,packedList_digit _ (Nat.two_pow_pos _) _ (by
        intro x hx
        have he:= modVectorCounts_bound p b ws x hx
        rw [Nat.pow_succ]; omega),List.getElem?_eq_getElem (by omega : i<(modVectorCounts p b ws).length)]
      rfl
    · rw [List.getElem?_eq_none (by simp;omega), List.getElem?_eq_none (by omega)]
  rw [h]
theorem adaptive_packed_exact (p b : Nat) (hp : 0<p) (ws : List Nat)
    (h : packedDigitSum p b (modCountPackedAux p b (digitMask b p) ws)=2^ws.length)
    (r : Nat) (hr : r<p) :
    ((modCountPackedAux p b (digitMask b p) ws>>>((b+1)*r)) &&& (2^(b+1)-1)) =
    residueCount p r (allSubsetSums ws) := by
  rw [packedDigitSum_correct p b hp ws] at h
  rw [modCountPackedAux_eq,modCountPacked_vector p b hp ws,
    Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul,
    packedList_digit _ (Nat.two_pow_pos _) _ (by
      intro x hx
      have he:=modVectorCounts_bound p b ws x hx
      rw [Nat.pow_succ];omega),
    adaptive_vector_exact p b hp ws h,vectorCounts_correct p hp ws r hr,multiplicities_sound p hp ws r]
#print axioms adaptive_packed_exact
end Erdos287
namespace Erdos287
end Erdos287
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def weights1409Fast : List Nat := [1,705,470,1057,282,235,604,1233,1096,141,1281,822,302,94,1321,548]
theorem packed1409Six_total :
    packedDigitSum 1409 6 (modCountPackedAux 1409 6 (digitMask 6 1409) weights1409Fast)=2^weights1409Fast.length := by decide +kernel
theorem packed1409Six_target :
    ((modCountPackedAux 1409 6 (digitMask 6 1409) weights1409Fast >>> (7*121)) &&& 127)=44 := by decide +kernel
theorem packed1409_exact_44 : residueCount 1409 121 (allSubsetSums weights1409Fast)=44 :=
    (adaptive_packed_exact 1409 6 (by decide) weights1409Fast packed1409Six_total 121 (by decide)).symm.trans packed1409Six_target
#print axioms packed1409_exact_44
end Erdos287
