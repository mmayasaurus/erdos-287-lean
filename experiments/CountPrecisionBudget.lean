module
public import Std
@[expose] public section
namespace Erdos287
/-- Known total count splits into the sum of low residues and the
remaining carry budget. -/
theorem count_budget_identity (q : Nat) (xs : List Nat) :
    xs.sum = (xs.map (·%q)).sum + q*(xs.map (·/q)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons,Nat.mul_add]
    have hx := Nat.mod_add_div x q
    omega
theorem all_exact_of_budget_zero (q : Nat) (xs : List Nat)
    (h : xs.sum=(xs.map (·%q)).sum) :
    ∀ x∈xs,x=x%q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons,List.map_cons] at h
    have ha := Nat.mod_le a q
    have hs : (xs.map (·%q)).sum≤xs.sum := by
      rw [count_budget_identity q xs]
      omega
    have he : xs.sum=(xs.map (·%q)).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · exact ih he x hx
/-- Knowing the aggregate unresolved carry count yields a separate upper
bound on any requested residue, even when full recovery is impossible. -/
theorem count_upper_budget (q : Nat) (xs : List Nat) (x : Nat) (hx : x∈xs) :
    x≤x%q+q*(xs.map (·/q)).sum := by
  have h : x/q∈xs.map (·/q) := List.mem_map.mpr ⟨x,hx,rfl⟩
  have hs : ∀ (ys : List Nat) (y : Nat), y∈ys → y≤ys.sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp
      · have h := ih y hy
        simp only [List.sum_cons]
        omega
  have hs := hs _ _ h
  have hh := Nat.mul_le_mul_left q hs
  have he := Nat.mod_add_div x q
  omega
#print axioms count_budget_identity
#print axioms all_exact_of_budget_zero
#print axioms count_upper_budget
end Erdos287
