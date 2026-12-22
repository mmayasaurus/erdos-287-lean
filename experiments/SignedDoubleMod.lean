module
public import SignedForcedRow
public import RequestBitset
@[expose] public section
namespace Erdos287
/-- An exact zero multiple in one normalization can be tested using any
second modulus, which may be much smaller than the original prime. -/
theorem signed_zero_small_mod (p A m B : Nat) (f : Nat → Int) (g : Nat → Nat) (req cs : List Nat)
    (hnd : cs.Nodup)
    (hf : ∀ c ∈ cs, f c % (p:Int) = ((m*(A/c):Nat):Int) % (p:Int))
    (hg : ∀ c ∈ cs, f c % (B:Int) = (g c : Int) % (B:Int))
    (hspan : ∀ x : Int, rowLower f req cs ≤ x → x ≤ rowUpper f req cs →
      x % (p:Int) = 0 → x = 0)
    (hcheck : ∀ ks ∈ choices cs, (∀ r ∈ req, r ∈ cs → r ∈ ks) →
      (ks.map g).sum % B ≠ 0)
    (ks : List Nat) (hm : ks ∈ choices cs) (he : p ∣ (ks.map (fun c => A/c)).sum)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) : False := by
  have hs := choices_sublist hm
  obtain ⟨hl,hu⟩ := required_signed_range f req cs ks hnd hs hreq
  have hh := signed_sum_congruence p A m f ks (fun c hc => hf c (hs.subset hc))
  have hz : ((m*(ks.map (fun c => A/c)).sum:Nat):Int) % (p:Int) = 0 := by
    obtain ⟨t,ht⟩ := he
    rw [ht]
    simp [Nat.mul_left_comm]
  have hzero := hspan _ hl hu (hh.trans hz)
  have help (ys : List Nat) (hy : ∀ c ∈ ys, c ∈ cs) :
      ((ys.map f).sum)%(B:Int) = (((ys.map g).sum:Nat):Int)%(B:Int) := by
    induction ys with
    | nil => simp
    | cons c ys ih =>
      have hc := hg c (hy c (by simp))
      have ht := ih (fun d hd => hy d (by simp [hd]))
      simp only [List.map_cons,List.sum_cons]
      rw [Int.add_emod,hc,ht,← Int.add_emod]
      simp
  have hc := help ks hs.subset
  rw [hzero] at hc
  have hn : (ks.map g).sum % B = 0 := by
    have h := hc.symm
    simp at h
    exact_mod_cast h
  exact hcheck ks hm hreq hn
def signed742289 : Nat → Int := fun c =>
  ([-142560,-71280,-47520,-35640,-28512,-23760,-126407,-17820,
     -15840,-14256,-12960,-11880,46133,307941,-9504,-8910,-95714,
     -7920,-46571,-7128,205294,-6480,-135292,-5940] : List Int)[c-1]?.getD 0
def mod198weights : Nat → Nat := fun c => (signed742289 c % 198).toNat

-- Fast exact optional/required subset residues for arbitrary nonnegative weight functions.
def requestBitsFn (p : Nat) (f : Nat → Nat) (req : List Nat) : List Nat → Nat
  | [] => 1
  | c::cs =>
    let x := requestBitsFn p f req cs
    let y := rotateResidues p (f c) x
    if c ∈ req then y else x ||| y

theorem requestBitsFn_complete (p : Nat) (f : Nat → Nat) (hp : 0 < p)
    (req cs ks : List Nat) (hnd : cs.Nodup) (hs : ks.Sublist cs)
    (hreq : ∀ r ∈ req, r ∈ cs → r ∈ ks) :
    (requestBitsFn p f req cs).testBit ((ks.map f).sum % p) = true := by
  induction hs with
  | slnil => simp [requestBitsFn,Nat.testBit_zero]
  | @cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hnot : c ∉ req := by
      intro hc
      exact (List.nodup_cons.mp hnd).1 (hs.subset (hreq c hc (by simp)))
    rw [requestBitsFn,ite_eq_right hnot,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inl (ih hnd' (fun r hr hmem => hreq r hr (by simp [hmem])))
  | @cons_cons l1 l2 c hs ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hreq' : ∀ r ∈ req, r ∈ l2 → r ∈ l1 := by
      intro r hr hmem
      rcases List.mem_cons.mp (hreq r hr (by simp [hmem])) with h | h
      · subst r; exact False.elim ((List.nodup_cons.mp hnd).1 hmem)
      · exact h
    have hb := ih hnd' hreq'
    have hc := rotateResidues_complete p (f c) _ _ hp (Nat.mod_lt _ hp) hb
    rw [Nat.add_mod_mod] at hc
    simp only [List.map_cons,List.sum_cons]
    rw [requestBitsFn]
    split
    · exact hc
    · rw [Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr hc

theorem signed742289_omit14_small198 :
    ∀ ks ∈ choices (List.range' 1 24),
    742289 ∣ (ks.map (fun c => 5354228880/c)).sum → 14 ∉ ks := by
  intro ks hm he h14
  refine signed_zero_small_mod 742289 5354228880 316949 198 signed742289 mod198weights [14]
    (List.range' 1 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ?_ ?_ ks hm he ?_
  · intro x hlo hhi hx
    have hl : -563953 ≤ x := hlo
    have hu : x ≤ 559368 := hhi
    change x % (742289:Int) = 0 at hx
    omega
  · intro ys hy hr
    intro h
    have hb := requestBitsFn_complete 198 mod198weights (by decide) [14] _ ys
      (by decide +kernel) (choices_sublist hy) hr
    rw [h] at hb
    have ck : (requestBitsFn 198 mod198weights [14] (List.range' 1 24)).testBit 0 = false := by decide +kernel
    rw [ck] at hb
    contradiction
  · intro r hr _
    have h : r = 14 := by simpa using hr
    simpa [h] using h14
#print axioms signed742289_omit14_small198
#print axioms signed_zero_small_mod
end Erdos287
