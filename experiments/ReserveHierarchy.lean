import ReserveGridExtension
open scoped BigOperators
namespace Erdos287

/-- At a fixed final clearing grid, a hierarchy refines the
currently covered lattice by one digit reserve at a time.
This avoids any appeal to approximation or a limiting argument. -/
inductive ReserveHierarchy (w:ℕ→ℕ) : Finset ℕ→ℕ→ℕ→ℕ→Prop
  | seed (C:Finset ℕ) (s a b:ℕ) (hs:0<s)
      (hC:∀ i∈C,s∣w i) (h:attainsInterval C (fun i=>w i/s) a b) :
      ReserveHierarchy w C s a b
  | width {C:Finset ℕ} {s a b:ℕ} (i:ℕ)
      (hprev:ReserveHierarchy w C s a b)
      (hi:i∉C) (hsi:s∣w i) (hab:a≤b) (hw:w i/s≤b-a+1) :
      ReserveHierarchy w (insert i C) s a (b+w i/s)
  | digit {C:Finset ℕ} {s a b:ℕ} (R:Finset ℕ) (p t:ℕ)
      (hprev:ReserveHierarchy w C s a b)
      (hp:0<p) (ht:0<t) (hst:s=p*t) (hdis:Disjoint C R)
      (hR:∀ i∈R,t∣w i)
      (hres:∀ r<p,∃ U⊆R,(∑ i∈U,w i/t)%p=r) :
      ReserveHierarchy w (C∪R) t (p*a+∑ i∈R,w i/t) (p*b)

theorem reserve_hierarchy_sound (w:ℕ→ℕ) (C:Finset ℕ) (s a b:ℕ)
    (h:ReserveHierarchy w C s a b) :
    0<s ∧ (∀ i∈C,s∣w i) ∧ attainsInterval C (fun i=>w i/s) a b := by
  induction h with
  | seed C s a b hs hC h =>exact ⟨hs,hC,h⟩
  | width i hprev hi hsi hab hw ih =>
    refine ⟨ih.1,?_,reserve_width_extend _ _ _ _ _ hi hab hw ih.2.2⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hsi
    · exact ih.2.1 j hj
  | digit R p t hprev hp ht hst hd hR hr ih =>
    subst_vars
    refine ⟨ht,?_,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hc|hr'
      · exact dvd_trans (dvd_mul_left _ _) (ih.2.1 i hc)
      · exact hR i hr'
    · apply reserve_digit_refine _ _ (fun i=>w i/t) _ _ p hp hd _ _ hr
      · intro i hi
        obtain ⟨j,hj⟩ := ih.2.1 i hi
        rw [hj,show p*t*j=t*(p*j) by ring,Nat.mul_comm t (p*j),Nat.mul_div_cancel _ ht]
        exact dvd_mul_right _ _
      · intro n ha hb
        obtain ⟨U,hU,hU'⟩ := ih.2.2 n ha hb
        refine ⟨U,hU,?_⟩
        simpa [Nat.div_div_eq_div_mul,Nat.mul_comm] using hU'
#print axioms reserve_hierarchy_sound
end Erdos287
