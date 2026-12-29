import CompactGenericAligned
namespace CompactWideRecurrence
set_option maxHeartbeats 0
open scoped BigOperators

theorem recurrence_indices_bounded {ι:Type*} [Fintype ι] (p:ι→ℕ)
    (hp:∀ i,1<p i) (L:ℕ) (hP:∀ i,p i≤L) (K:ℕ):
    ∃ n m:ℕ,n+K<m ∧ m≤(100*L)^(Fintype.card ι)*(K+1) ∧
       ∀ i,normalizedBin (p i) n=normalizedBin (p i) m := by
  classical
  let Q:ℕ:=(100*L)^(Fintype.card ι)
  let f:Fin (Q+1)→(ι→Fin (100*L)):=fun n i=>
    ⟨normalizedBin (p i) (n*(K+1)),lt_of_lt_of_le (bin_bounds (n:=n*(K+1)) (hp i)).2 (by have :=hP i;omega)⟩
  have hh:Fintype.card (ι→Fin (100*L))<Fintype.card (Fin (Q+1)):=by simp [Q,Fintype.card_fun]
  obtain ⟨a,b,hab,he⟩:=Fintype.exists_ne_map_eq_of_card_lt f hh
  have hordered:∃ a b:Fin (Q+1),a<b ∧ f a=f b:=by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  obtain ⟨a,b,hab,he⟩:=hordered
  have hab':(a:ℕ)<(b:ℕ):=hab
  have hB:(b:ℕ)≤Q:=by have :=b.isLt;omega
  have hmul:=Nat.mul_le_mul_right (K+1) (show (a:ℕ)+1≤(b:ℕ) by omega)
  refine ⟨a*(K+1),b*(K+1),by nlinarith, Nat.mul_le_mul_right _ hB,?_⟩
  intro i
  exact congrArg (fun g:ι→Fin (100*L)=>(g i).val) he

#print axioms recurrence_indices_bounded
end CompactWideRecurrence
