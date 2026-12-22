module
public import ResidueDP
@[expose] public section
namespace Erdos287
/-- Residues of subsets forced to contain each requested cofactor. -/
def requestSums (p A : Nat) (req : List Nat) : List Nat → List Nat
  | [] => [0]
  | c::cs =>
    let rs := requestSums p A req cs
    let plus := rs.map (fun u => (A/c+u)%p)
    if c ∈ req then plus else rs ++ plus

theorem requestSums_sound (p A : Nat) (req cs ks : List Nat)
    (hnd : cs.Nodup) (hs : ks.Sublist cs)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) :
    (ks.map (fun c => A/c)).sum % p ∈ requestSums p A req cs := by
  induction hs with
  | slnil => simp [requestSums]
  | @cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hnot : c ∉ req := by
      intro hc
      exact (List.nodup_cons.mp hnd).1 (hs.subset (hreq c hc (by simp)))
    rw [requestSums, ite_eq_right hnot, List.mem_append]
    exact Or.inl (ih hnd' (fun r hr hmem => hreq r hr (by simp [hmem])))
  | @cons_cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hreq' : ∀ r ∈ req, r ∈ l2 → r ∈ l1 := by
      intro r hr hmem
      have hm := hreq r hr (by simp [hmem])
      rcases List.mem_cons.mp hm with h | h
      · subst r
        exact False.elim ((List.nodup_cons.mp hnd).1 hmem)
      · exact h
    have hr := ih hnd' hreq'
    have hp : (List.map (fun c => A/c) (c::l1)).sum % p ∈
        (requestSums p A req l2).map (fun u => (A/c+u)%p) := by
      apply List.mem_map.mpr
      exact ⟨_,hr,by simp only [List.map_cons,List.sum_cons,Nat.add_mod_mod]⟩
    rw [requestSums]
    split
    · exact hp
    · rw [List.mem_append]
      exact Or.inr hp

theorem forbidden_request_enum (p A : Nat) (req cs : List Nat)
    (hnd : cs.Nodup) (hcheck : (requestSums p A req cs).contains 0 = false)
    (ks : List Nat) (hks : ks ∈ choices cs)
    (he : p ∣ (ks.map (fun c => A/c)).sum)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) : False := by
  have h := requestSums_sound p A req cs ks hnd (choices_sublist hks) hreq
  rw [Nat.mod_eq_zero_of_dvd he] at h
  have hh := List.contains_iff_mem.mpr h
  rw [hcheck] at hh
  contradiction
#print axioms forbidden_request_enum
end Erdos287
