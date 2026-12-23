module
public import ConditionalRowCompact
public import RowPropagationActual
@[expose] public section
namespace Erdos287
/-- The compact checker covers every selected sublist of a row,
including when chosen sites are required. The mask has one Boolean
per cofactor, and weights need not be distinct. -/
theorem sublist_conditional_empty (ws : List Nat) (xs : List Nat) (h : xs.Sublist ws) :
    (xs.sum,xs.length)∈conditionalSums (ws.map (fun w=>(w,false))) := by
  induction h with
  | slnil => simp [conditionalSums]
  | cons a h ih =>
    simp [conditionalSums,ih]
  | cons_cons a h ih =>
    simp only [List.map_cons,conditionalSums,Bool.false_eq_true,↓reduceIte,List.sum_cons,List.length_cons]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(_, _),ih,rfl⟩

theorem sublist_conditional_mark (xs cs : List Nat) (w : Nat→Nat) (j : Nat)
    (h : xs.Sublist cs) (hJ : j∈xs) (hn : cs.Nodup) :
    ((xs.map w).sum,xs.length)∈conditionalSums (cs.map (fun c=>(w c,c==j))) := by
  induction h with
  | slnil => simp at hJ
  | @cons l r a h ih =>
    have hne : a≠j := by intro he;subst a; exact (List.nodup_cons.mp hn).1 (h.subset hJ)
    simp [conditionalSums,hne,ih hJ (List.nodup_cons.mp hn).2]
  | @cons_cons l r a h ih =>
    by_cases he : a=j
    · subst a
      have hnot : j∉r := (List.nodup_cons.mp hn).1
      have hm : r.map (fun c=>(w c,c==j))=(r.map w).map (fun x=>(x,false)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro c hc
        simp [show c≠j from fun e=>hnot (e ▸ hc)]
      simp only [List.map_cons,conditionalSums,beq_self_eq_true,↓reduceIte,List.sum_cons,List.length_cons]
      rw [hm]
      apply List.mem_map.mpr
      exact ⟨(_, _),sublist_conditional_empty _ _ (h.map w),by simp⟩
    · have hj : j∈l := by simpa [he,Ne.symm he] using hJ
      simp only [List.map_cons,conditionalSums,beq_iff_eq,he,↓reduceIte,List.sum_cons,List.length_cons]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(_, _),ih hj (List.nodup_cons.mp hn).2,rfl⟩
#print axioms sublist_conditional_mark
end Erdos287
