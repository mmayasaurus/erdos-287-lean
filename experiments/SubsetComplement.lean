module
public import RequestBitsetIff
@[expose] public section
namespace Erdos287
theorem subset_complement_sum (ws vs : List Nat) (h : vs.Sublist ws) :
    ∃ cs : List Nat, cs.Sublist ws ∧ vs.sum + cs.sum = ws.sum := by
  induction h with
  | slnil => exact ⟨[], List.Sublist.slnil,by simp⟩
  | cons w h ih =>
    obtain ⟨cs,hc,he⟩ := ih
    exact ⟨w::cs,List.Sublist.cons_cons _ hc,by simp only [List.sum_cons]; omega⟩
  | cons_cons w h ih =>
    obtain ⟨cs,hc,he⟩ := ih
    exact ⟨cs,List.Sublist.cons _ hc,by simp only [List.sum_cons]; omega⟩

/-- A target and its reflection about the total optional weight have
equivalent subset feasibility, exact for arbitrary lists. -/
theorem subset_residue_reflection (p : Nat) (hp : 0 < p) (ws : List Nat)
    (r : Nat) (hr : r < p) :
    (∃ vs : List Nat, vs.Sublist ws ∧ vs.sum % p = r) →
    ∃ cs : List Nat, cs.Sublist ws ∧ cs.sum % p = (ws.sum%p+p-r)%p := by
  intro h
  obtain ⟨vs,hv,he⟩ := h
  obtain ⟨cs,hc,hs⟩ := subset_complement_sum ws vs hv
  refine ⟨cs,hc,?_⟩
  have hsmod := congrArg (fun n => n%p) hs
  rw [Nat.add_mod,he] at hsmod
  have hcmod := Nat.mod_lt cs.sum hp
  have htotal := Nat.mod_lt ws.sum hp
  by_cases hlt : r+cs.sum%p < p
  · rw [Nat.mod_eq_of_lt hlt] at hsmod
    have e : ws.sum%p+p-r = p+cs.sum%p := by omega
    rw [e,Nat.add_mod_left,Nat.mod_eq_of_lt hcmod]
  · have e : r+cs.sum%p = p+(r+cs.sum%p-p) := by omega
    have hh : (r+cs.sum%p)%p = r+cs.sum%p-p := by
      calc
        (r+cs.sum%p)%p = (p+(r+cs.sum%p-p))%p := congrArg (fun n => n%p) e
        _ = r+cs.sum%p-p := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : r+cs.sum%p-p<p)]
    rw [hh] at hsmod
    have hsum : ws.sum%p+p-r = cs.sum%p := by omega
    rw [hsum,Nat.mod_eq_of_lt hcmod]
#print axioms subset_residue_reflection
end Erdos287
