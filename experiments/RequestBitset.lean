module
public import SaturationCertificate
@[expose] public section
namespace Erdos287

/-- Rotating a residue known to be present preserves its witness at the
translated residue. -/
theorem rotateResidues_complete (p w x u : Nat) (hp : 0 < p) (hu : u < p)
    (h : x.testBit u = true) :
    (rotateResidues p w x).testBit ((w+u)%p) = true := by
  let v := w%p
  have hv : v < p := Nat.mod_lt _ hp
  have hwu : (w+u)%p = (v+u)%p := by
    dsimp [v]
    rw [Nat.mod_add_mod]
  rw [hwu]
  by_cases hlt : v+u < p
  · rw [Nat.mod_eq_of_lt hlt]
    simp only [rotateResidues, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    left
    have hdiff : v+u-w%p = u := by dsimp [v]; omega
    exact ⟨⟨by dsimp [v]; omega,by rw [hdiff]; exact h⟩,hlt⟩
  · have hh : (v+u)%p = v+u-p := by
      have he : v+u = p+(v+u-p) := by omega
      calc
        (v+u)%p = (p+(v+u-p))%p := congrArg (fun n => n%p) he
        _ = v+u-p := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : v+u-p<p)]
    rw [hh]
    simp only [rotateResidues, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    right
    have he : p-w%p+(v+u-p)=u := by dsimp [v] at *; omega
    rw [he]
    exact ⟨h,hu⟩

/-- Bitset for required-subset feasibility; unlike enumeration, the number
of bit positions does not grow with the number of optional labels. -/
def requestBits (p A : Nat) (req : List Nat) : List Nat → Nat
  | [] => 1
  | c::cs =>
    let x := requestBits p A req cs
    let y := rotateResidues p (A/c) x
    if c ∈ req then y else x ||| y

theorem requestBits_complete (p A : Nat) (hp : 0 < p) (req cs ks : List Nat)
    (hnd : cs.Nodup) (hs : ks.Sublist cs)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) :
    (requestBits p A req cs).testBit ((ks.map (fun c => A/c)).sum % p) = true := by
  induction hs with
  | slnil => simp [requestBits, Nat.testBit_zero]
  | @cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hnot : c ∉ req := by
      intro hc
      exact (List.nodup_cons.mp hnd).1 (hs.subset (hreq c hc (by simp)))
    rw [requestBits,ite_eq_right hnot,Nat.testBit_or,Bool.or_eq_true]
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
    have hb := ih hnd' hreq'
    have hc := rotateResidues_complete p (A/c) _ _ hp (Nat.mod_lt _ hp) hb
    rw [Nat.add_mod_mod] at hc
    simp only [List.map_cons,List.sum_cons]
    rw [requestBits]
    split
    · exact hc
    · rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr hc

theorem forbidden_request_bits (p A : Nat) (hp : 0 < p) (req cs : List Nat)
    (hnd : cs.Nodup) (hcheck : (requestBits p A req cs).testBit 0 = false)
    (ks : List Nat) (hks : ks ∈ choices cs)
    (he : p ∣ (ks.map (fun c => A/c)).sum)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) : False := by
  have h := requestBits_complete p A hp req cs ks hnd (choices_sublist hks) hreq
  rw [Nat.mod_eq_zero_of_dvd he,hcheck] at h
  contradiction
#print axioms forbidden_request_bits
end Erdos287
