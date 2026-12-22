module
public import RequestBitset
@[expose] public section
namespace Erdos287
/-- Each set bit of a rotated row originates at a valid residue. -/
theorem rotateResidues_sound (p w x r : Nat) (hp : 0 < p) (hr : r < p)
    (h : (rotateResidues p w x).testBit r = true) :
    ∃ u, u < p ∧ x.testBit u = true ∧ (w+u)%p=r := by
  simp only [rotateResidues,Nat.testBit_or,Nat.testBit_and,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw := Nat.mod_lt w hp
  rcases h with ⟨⟨hge,hbit⟩,_⟩ | ⟨hbit,hidx⟩
  · refine ⟨r-w%p,by omega,hbit,?_⟩
    rw [← Nat.mod_add_mod]
    have he : w%p+(r-w%p)=r := by omega
    rw [he,Nat.mod_eq_of_lt hr]
  · refine ⟨p-w%p+r,hidx,hbit,?_⟩
    rw [← Nat.mod_add_mod]
    have he : w%p+(p-w%p+r)=p+r := by omega
    rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
/-- Every set bit realizes a subset satisfying all requested labels. -/
theorem requestBits_sound (p A : Nat) (hp : 0 < p) (req cs : List Nat) (r : Nat)
    (hr : r < p) (h : (requestBits p A req cs).testBit r = true) :
    ∃ ks : List Nat, ks.Sublist cs ∧
      (∀ a ∈ req, a ∈ cs → a ∈ ks) ∧ (ks.map (fun c => A/c)).sum % p = r := by
  induction cs generalizing r with
  | nil =>
    have h0 : r = 0 := by
      change (2^0).testBit r = true at h
      rw [Nat.testBit_two_pow] at h
      exact (of_decide_eq_true h).symm
    exact ⟨[],List.Sublist.slnil,by simp,by simp [h0]⟩
  | cons c cs ih =>
    have take (hrot : (rotateResidues p (A/c) (requestBits p A req cs)).testBit r = true) :
        ∃ ks : List Nat, ks.Sublist (c::cs) ∧
          (∀ a ∈ req, a ∈ c::cs → a ∈ ks) ∧ (ks.map (fun c => A/c)).sum % p = r := by
      obtain ⟨u,hu,hb,he⟩ := rotateResidues_sound p (A/c) _ r hp hr hrot
      obtain ⟨ks,hsub,hreq,hsum⟩ := ih u hu hb
      refine ⟨c::ks,List.Sublist.cons_cons c hsub,?_,?_⟩
      · intro a ha hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp
        · exact List.mem_cons_of_mem _ (hreq a ha hm)
      · simp only [List.map_cons,List.sum_cons]
        rw [Nat.add_mod,hsum,Nat.mod_add_mod,he]
    rw [requestBits] at h
    split at h
    · exact take h
    · rename_i hc
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨ks,hsub,hreq,hsum⟩ := ih r hr h
        refine ⟨ks,List.Sublist.cons c hsub,?_,hsum⟩
        intro a ha hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact False.elim (hc ha)
        · exact hreq a ha hm
      · exact take h
#print axioms requestBits_sound
end Erdos287
