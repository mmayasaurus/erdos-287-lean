module
public import RequestEnumerate
@[expose] public section
namespace Erdos287

def rowLower (f : Nat → Int) (req cs : List Nat) : Int :=
  (cs.map (fun c => if c ∈ req then f c else min 0 (f c))).sum
def rowUpper (f : Nat → Int) (req cs : List Nat) : Int :=
  (cs.map (fun c => if c ∈ req then f c else max 0 (f c))).sum

theorem required_signed_range (f : Nat → Int) (req cs ks : List Nat)
    (hnd : cs.Nodup) (hs : ks.Sublist cs)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) :
    rowLower f req cs ≤ (ks.map f).sum ∧ (ks.map f).sum ≤ rowUpper f req cs := by
  induction hs with
  | slnil => simp [rowLower,rowUpper]
  | @cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hnot : c ∉ req := by
      intro hc
      exact (List.nodup_cons.mp hnd).1 (hs.subset (hreq c hc (by simp)))
    obtain ⟨hl,hu⟩ := ih hnd' (fun r hr hm => hreq r hr (by simp [hm]))
    have hlc : min 0 (f c) ≤ 0 := Int.min_le_left _ _
    have huc : 0 ≤ max 0 (f c) := Int.le_max_left _ _
    simp only [rowLower,rowUpper,List.map_cons,List.sum_cons,ite_eq_right hnot] at *
    exact ⟨by omega,by omega⟩
  | @cons_cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hreq' : ∀ r ∈ req, r ∈ l2 → r ∈ l1 := by
      intro r hr hm
      rcases List.mem_cons.mp (hreq r hr (by simp [hm])) with h | h
      · subst r; exact False.elim ((List.nodup_cons.mp hnd).1 hm)
      · exact h
    obtain ⟨hl,hu⟩ := ih hnd' hreq'
    by_cases hc : c ∈ req
    · simp only [rowLower,rowUpper,List.map_cons,List.sum_cons,ite_eq_left hc] at *
      exact ⟨by omega,by omega⟩
    · have hlc : min 0 (f c) ≤ f c := Int.min_le_right _ _
      have huc : f c ≤ max 0 (f c) := Int.le_max_right _ _
      simp only [rowLower,rowUpper,List.map_cons,List.sum_cons,ite_eq_right hc] at *
      exact ⟨by omega,by omega⟩

/-- The signed weights need only agree modulo p with a common scalar
multiple of the cleared row weights. -/
theorem signed_sum_congruence (p A m : Nat) (f : Nat → Int) (ks : List Nat)
    (hf : ∀ c ∈ ks, (f c) % (p:Int) = ((m*(A/c):Nat):Int) % (p:Int)) :
    ((ks.map f).sum) % (p:Int) = ((m*(ks.map (fun c => A/c)).sum:Nat):Int) % (p:Int) := by
  induction ks with
  | nil => simp
  | cons c cs ih =>
    have hc := hf c (by simp)
    have ht := ih (fun d hd => hf d (by simp [hd]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [Int.add_emod,hc,ht,← Int.add_emod]
    simp

/-- A requested cofactor cannot appear in a zero row when the permitted
signed sum interval contains no multiple of the modulus. -/
theorem forbidden_request_signed (p A m : Nat) (f : Nat → Int) (req cs : List Nat)
    (hnd : cs.Nodup) (hf : ∀ c ∈ cs, (f c) % (p:Int) = ((m*(A/c):Nat):Int) % (p:Int))
    (hspan : ∀ x : Int, rowLower f req cs ≤ x → x ≤ rowUpper f req cs → x % (p:Int) ≠ 0)
    (ks : List Nat) (hk : ks ∈ choices cs)
    (he : p ∣ (ks.map (fun c => A/c)).sum)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) : False := by
  have hs := choices_sublist hk
  obtain ⟨hl,hu⟩ := required_signed_range f req cs ks hnd hs hreq
  have hm := signed_sum_congruence p A m f ks (fun c hc => hf c (hs.subset hc))
  have hz : ((m*(ks.map (fun c => A/c)).sum:Nat):Int) % (p:Int) = 0 := by
    obtain ⟨t,ht⟩ := he
    rw [ht]
    simp [Nat.mul_left_comm]
  exact hspan _ hl hu (hm.trans hz)
#print axioms forbidden_request_signed
end Erdos287
