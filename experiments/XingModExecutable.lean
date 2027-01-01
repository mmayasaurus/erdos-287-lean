import XingModRowSearchReduced
open scoped BigOperators
namespace Erdos287

/-- This is a finite executable implementation of the reduced
prime-row predicate. One DP calculation per prime is sufficient. -/
def xingModRejectBool (P U:Finset ℕ) (Y M J:ℕ):Bool :=
  (Nat.primesLE M).sort.any fun p=>
    let e:=Nat.log p M
    let Q:=p^e
    let H:=M/Q
    if 0<e∧Y<Q∧0<H∧H≤J∧H<p then
      let I:=Finset.Icc 1 H
      let F:=I.filter fun j=>Q*j∈P
      let V:=I.filter fun j=>Q*j∈U
      let D:=Nat.lcmUpto H
      decide ((p-(∑ j∈F,D/j)%p)%p∉xingTopModDP p (fun j=>D/j) ((V\F).sort (·≤·)))
    else false

theorem xing_mod_reject_bool_iff (P U:Finset ℕ) (Y M J:ℕ) (hPU:P⊆U):
    xingModRejectBool P U Y M J=true ↔ xingModCanReject P U Y M J := by
  rw [xing_mod_reject_reduced P U Y M J hPU]
  unfold xingModRejectBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,h⟩
    refine ⟨p,(by simpa using hp),?_⟩
    dsimp at h ⊢
    split at h
    · rename_i hc
      exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,of_decide_eq_true h⟩
    · contradiction
  · rintro ⟨p,hp,he,hy,hH,hJ,hpH,hm⟩
    refine ⟨p,(by simpa using hp),?_⟩
    dsimp
    rw [if_pos ⟨he,hy,hH,hJ,hpH⟩]
    exact decide_eq_true hm

#print axioms xing_mod_reject_bool_iff
end Erdos287
