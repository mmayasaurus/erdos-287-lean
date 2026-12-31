import CompactDemandGridMissing
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def countMassSearch (w:ℕ→ℕ) (T:ℕ):List ℕ→ℕ→Bool
  | _,0 => T==0
  | [],_+1 => false
  | x::xs,k+1 =>
    if T>( (x::xs).take (k+1) |>.map w).sum then false
    else (if w x≤T then countMassSearch w (T-w x) xs k else false) ||
      countMassSearch w T xs (k+1)
termination_by xs k => xs.length

theorem sorted_prefix_weight_bound (w:ℕ→ℕ) (xs ys:List ℕ)
    (hs:ys.Sublist xs) (ho:xs.Pairwise (fun a b=>w b≤w a)):
    (ys.map w).sum≤((xs.take ys.length).map w).sum := by
  induction hs with
  | slnil => simp
  | @cons ys xs x hs ih =>
    have ht:=ih (List.pairwise_cons.mp ho).2
    cases ys with
    | nil => simp
    | cons y ys =>
      have hlen:ys.length<xs.length:=by
        have :=hs.length_le
        simp at this
        omega
      have hlast: xs[ys.length]∈xs:=List.getElem_mem _
      have hw:= (List.pairwise_cons.mp ho).1 _ hlast
      simp only [List.length_cons,List.take_succ_cons,List.map_cons,List.sum_cons] at *
      have htake:xs.take (ys.length+1)=xs.take ys.length++[xs[ys.length]]:=by
        rw [List.take_succ_eq_append_getElem hlen]
      rw [htake,List.map_append,List.sum_append] at ht
      simp only [List.map_singleton,List.sum_singleton] at ht
      omega
  | @cons_cons ys xs x hs ih =>
    have ht:=ih (List.pairwise_cons.mp ho).2
    simp only [List.length_cons,List.take_succ_cons,List.map_cons,List.sum_cons]
    omega

theorem countMassSearch_complete (w:ℕ→ℕ) (T:ℕ) (xs ys:List ℕ)
    (ho:xs.Pairwise (fun a b=>w b≤w a)) (hs:ys.Sublist xs)
    (he:(ys.map w).sum=T):
    countMassSearch w T xs ys.length=true := by
  induction hs generalizing T with
  | slnil => simp [countMassSearch] at *; omega
  | @cons ys xs x hs ih =>
    cases ys with
    | nil => simp [countMassSearch] at *; omega
    | cons y ys =>
      have hb:=sorted_prefix_weight_bound w (x::xs) (y::ys) (List.Sublist.cons x hs) ho
      rw [he] at hb
      simp only [List.length_cons] at hb ⊢
      rw [countMassSearch,if_neg (not_lt.mpr hb),Bool.or_eq_true]
      exact Or.inr (ih T (List.pairwise_cons.mp ho).2 he)
  | @cons_cons ys xs x hs ih =>
    have hb:=sorted_prefix_weight_bound w (x::xs) (x::ys) (List.Sublist.cons_cons x hs) ho
    rw [he] at hb
    have he':(ys.map w).sum=T-w x:=by simp at he;omega
    have hw:w x≤T:=by simp at he;omega
    simp only [List.length_cons] at hb ⊢
    rw [countMassSearch,if_neg (not_lt.mpr hb),if_pos hw,Bool.or_eq_true]
    exact Or.inl (ih (T-w x) (List.pairwise_cons.mp ho).2 he')

#print axioms sorted_prefix_weight_bound
#print axioms countMassSearch_complete
end Erdos287
