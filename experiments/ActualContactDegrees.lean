import TerminalPoolWeightedContact
open scoped BigOperators
namespace Erdos287

/-- Actual retained endpoint degrees bound a weighted contact family.
Every physical contact is charged to at least one retained site, not
to a worst-case count for each prime. -/
theorem weighted_contact_vertex_cover (C X:Finset ℕ) (w:ℕ→ℚ)
    (hw:∀ d∈C,0≤w d)
    (hcover:∀ d∈C,d∈X ∨ d+1∈X) :
    (∑ d∈C,w d)≤ ∑ x∈X,∑ d∈C.filter (fun d=>d=x ∨ d+1=x),w d := by
  classical
  have hs:∀ d∈C,w d≤∑ x∈X,if d=x ∨ d+1=x then w d else 0:=by
    intro d hd
    rcases hcover d hd with h|h
    · exact (show w d=(if d=d ∨ d+1=d then w d else 0) by simp).trans_le
        (Finset.single_le_sum (f:=fun x=>if d=x ∨ d+1=x then w d else 0) (fun x hx=>by split_ifs <;> simp [hw d hd]) h)
    · exact (show w d=(if d=d+1 ∨ d+1=d+1 then w d else 0) by simp).trans_le
        (Finset.single_le_sum (f:=fun x=>if d=x ∨ d+1=x then w d else 0) (fun x hx=>by split_ifs <;> simp [hw d hd]) h)
  calc
    _≤∑ d∈C,∑ x∈X,if d=x ∨ d+1=x then w d else 0:=Finset.sum_le_sum hs
    _=∑ x∈X,∑ d∈C.filter (fun d=>d=x ∨ d+1=x),w d:=by
      rw [Finset.sum_comm]
      simp [Finset.sum_filter]

/-- Weighted row score has a strict top-r threshold certificate: at
most r choices are selected, and excesses above t are charged only
on the sites actually capable of producing them. -/
theorem contact_top_threshold (S R:Finset ℕ) (score:ℕ→ℚ) (r:ℕ) (t:ℚ)
    (ht:0≤t) (hS:S⊆R) (hcard:S.card≤r) :
    (∑ n∈S,score n)≤r*t+∑ n∈R,max 0 (score n-t) := by
  have h₁:(∑ n∈S,score n)≤∑ n∈S,(t+max 0 (score n-t)):=by
    apply Finset.sum_le_sum
    intro n hn
    linarith [le_max_right 0 (score n-t)]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂:(S.card:ℚ)*t≤r*t:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht
  have h₃:(∑ n∈S,max 0 (score n-t))≤∑ n∈R,max 0 (score n-t):=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>le_max_left _ _)
  linarith

/-- Sharp threshold bound when the high degree sites are sparse. -/
theorem contact_threshold_fixture :
    2*(1:ℚ)+∑ n∈({10,11,20}:Finset ℕ),max 0 ((if n=11 then 2 else 1:ℚ)-1)=3 := by
  decide +kernel
#print axioms weighted_contact_vertex_cover
#print axioms contact_top_threshold
#print axioms contact_threshold_fixture
end Erdos287
