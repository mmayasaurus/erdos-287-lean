module
public import Mathlib.Tactic.Abel
public import OffsetParity
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- The oddness of the anchored two-point correlation recovers the
membership of the target. The midpoint involution pairs off all
non-target entries; this is Rosa's identity (2) in finite form. -/
theorem anchored_correlation_parity (p : ℕ) (H : Finset (ZMod p))
    (V t : ZMod p) (hsym : ∀ x,x∈H↔V-x∈H)
    (h2 : ∀ x : ZMod p, x+x=t+t → x=t) :
    ((H.filter (fun x=>x-(t+t-V)∈H)).card)%2 =
      if t∈H then 1 else 0 := by
  classical
  let S := H.filter (fun x=>x-(t+t-V)∈H)
  let f : ZMod p→ZMod p := fun x=>t+t-x
  have hm : ∀ x∈S, f x∈S := by
    intro x hx
    have hx1 := (mem_filter.mp hx).1
    have hx2 := (mem_filter.mp hx).2
    have hx2' := (hsym _).mp hx2
    have hx1' := (hsym _).mp hx1
    apply mem_filter.mpr
    constructor
    · convert hx2' using 1 <;> simp [f] <;> abel
    · convert hx1' using 1 <;> simp [f] <;> abel
  have hinv : ∀ x,f (f x)=x := by intro x;dsimp [f];abel
  have hfix : ∀ x,f x=x → x=t := by
    intro x hx
    apply h2
    dsimp [f] at hx
    rw [sub_eq_iff_eq_add] at hx
    exact hx.symm
  have htm : t∈S↔t∈H := by
    have he : t-(t+t-V)=V-t := by abel
    simp [S,he,←hsym t]
  have ht : f t=t := by dsimp [f];abel
  have hfree : 2∣(S.erase t).card := by
    apply fixedfree_involution_even (S.erase t) f
    · intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨?_,hm x hx⟩
      intro e
      have he := congrArg f e
      rw [hinv,ht] at he
      exact hne he
    · intro x _;exact hinv x
    · intro x hx he
      exact (mem_erase.mp hx).1 (hfix x he)
  change S.card%2 = if t∈H then 1 else 0
  by_cases h : t∈H
  · rw [card_erase_of_mem (htm.mpr h)] at hfree
    have hp : 0<S.card := card_pos.mpr ⟨t,htm.mpr h⟩
    simp [h]
    omega
  · have hn : t∉S := fun e=>h (htm.mp e)
    rw [erase_eq_of_notMem hn] at hfree
    simp [h]
    omega
#print axioms anchored_correlation_parity
end Erdos287
