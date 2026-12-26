import PrimeInteriorResidue
import ContactPeriodBudget
open scoped BigOperators
namespace Erdos287

/-- At least B representatives of a prescribed residue in a wide
interior interval. Their physical sites are spaced by Q*P. -/
theorem interior_class_pool (a M Q P r B:ℕ) (hQ:0<Q) (hP:0<P)
    (hr:r<P) (hwide:a+Q*P*B<M) (hB:0<B) :
    ∃ S:Finset ℕ,S.card=B ∧ ∀ n∈S,a<n ∧ n<M ∧ Q∣n ∧ (n/Q)%P=r := by
  classical
  let k:=a/Q+1
  let c:=k+(r+P-k%P)%P
  have hrem:(r+P-k%P)%P<P:=Nat.mod_lt _ hP
  have hcl:k≤c:=by dsimp [c];omega
  have hcu:c<k+P:=by dsimp [c];omega
  have hmod:c%P=r:=by
    have hm:=Nat.mod_lt k hP
    have hv:k%P+(r+P-k%P)=r+P:=by omega
    have h1:(k+(r+P-k%P)%P)%P=(k%P+(r+P-k%P)%P)%P:=by
      simpa only [Nat.mod_mod] using (Nat.add_mod k ((r+P-k%P)%P) P)
    have h2:(k%P+(r+P-k%P))%P=(k%P+(r+P-k%P)%P)%P:=by
      simpa only [Nat.mod_mod] using (Nat.add_mod (k%P) (r+P-k%P) P)
    change (k+(r+P-k%P)%P)%P=r
    rw [h1,←h2,hv,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
  let f:=fun i:ℕ=>Q*(c+P*i)
  have hinj:Set.InjOn f (Finset.range B):=by
    intro i hi j hj he
    have hh:=Nat.eq_of_mul_eq_mul_left hQ he
    have he':P*i=P*j:=by omega
    exact Nat.eq_of_mul_eq_mul_left hP he'
  refine ⟨(Finset.range B).image f,by rw [Finset.card_image_of_injOn hinj,Finset.card_range],?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  have hi':i<B:=Finset.mem_range.mp hi
  have hl:a<Q*k:=by
    have h:=Nat.div_add_mod a Q
    have hr:=Nat.mod_lt a hQ
    dsimp [k]
    rw [Nat.mul_add,mul_one]
    omega
  have h1:a<Q*(c+P*i):=hl.trans_le (Nat.mul_le_mul_left _ (by omega))
  have h2:c≤a/Q+P:=by dsimp [k] at hcu;omega
  have h3:c+P*i≤a/Q+P*B:=by
    have hh:=Nat.mul_le_mul_left P (show i+1≤B by omega)
    rw [Nat.mul_add,mul_one] at hh
    omega
  have h4:Q*(c+P*i)≤a+Q*P*B:=by
    calc
      _≤Q*(a/Q+P*B):=Nat.mul_le_mul_left _ h3
      _=Q*(a/Q)+Q*P*B:=by ring
      _≤a+Q*P*B:=Nat.add_le_add_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self a Q) _
  refine ⟨h1,h4.trans_lt hwide,dvd_mul_right _ _,?_⟩
  dsimp [f]
  rw [Nat.mul_comm Q,Nat.mul_div_cancel _ hQ,Nat.add_mod,Nat.mul_mod]
  simp [hmod,Nat.mod_eq_of_lt hr]

/-- Among any pool of more than twice the number of existing
holes, some site is not adjacent to a hole. -/
theorem free_nonadjacent_pool (S F:Finset ℕ) (hS:∀ n∈S,0<n)
    (hcard:2*F.card<S.card) :
    ∃ n∈S,n-1∉F ∧ n+1∉F := by
  classical
  by_contra! h
  have hsub:S⊆(F.image (fun n=>n-1))∪(F.image (fun n=>n+1)):=by
    intro n hn
    by_cases hl:n-1∈F
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n-1,hl,by have :=hS n hn;omega⟩)
    · have hh:=h n hn hl
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n+1,hh,by omega⟩)
  have hh:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1:(F.image (fun n=>n-1)).card≤F.card:=Finset.card_image_le
  have h2:(F.image (fun n=>n+1)).card≤F.card:=Finset.card_image_le
  omega
#print axioms interior_class_pool
#print axioms free_nonadjacent_pool
end Erdos287
