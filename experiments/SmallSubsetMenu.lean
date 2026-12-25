import Mathlib.Tactic
def subsetMenu : List ℕ→List ℕ
  | [] => [0]
  | a::L => subsetMenu L ++ (subsetMenu L).map (a+·)
theorem subsetMenu_complete (L : List ℕ) (bs : List Bool) (h : bs.length=L.length) :
    ((L.zip bs).map (fun v=>if v.2 then v.1 else 0)).sum∈subsetMenu L := by
  induction L generalizing bs with
  | nil => simp [subsetMenu]
  | cons a L ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have hm := ih bs (by simpa using h)
      cases b
      · simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,Bool.false_eq_true,ite_false,zero_add,subsetMenu]
        exact List.mem_append_left _ hm
      · simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,ite_true,subsetMenu]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
#print axioms subsetMenu_complete
def modMenu (p : ℕ) : List ℕ→Finset ℕ
  | [] => {0}
  | a::L => modMenu p L ∪ (modMenu p L).image (fun r=>(a+r)%p)
theorem modMenu_complete (p : ℕ) (L : List ℕ) (bs : List Bool)
    (h : bs.length=L.length) :
    ((L.zip bs).map (fun v=>if v.2 then v.1 else 0)).sum%p∈modMenu p L := by
  induction L generalizing bs with
  | nil => simp [modMenu]
  | cons a L ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have hm := ih bs (by simpa using h)
      cases b
      · simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,Bool.false_eq_true,ite_false,zero_add,modMenu]
        exact Finset.mem_union.mpr (Or.inl hm)
      · simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,ite_true,modMenu]
        apply Finset.mem_union.mpr
        apply Or.inr
        apply Finset.mem_image.mpr
        refine ⟨_,hm,?_⟩
        rw [Nat.add_mod a, Nat.add_mod a]
        simp
#print axioms modMenu_complete
