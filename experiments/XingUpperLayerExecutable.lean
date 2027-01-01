import XingUpperLayerPinned
open scoped BigOperators
namespace Erdos287

/-- Check all required upper prefixes up to depth R, subject to a
cofactor cap Hmax and modulus cap Wmax. This bounds computation while
allowing multiple valuation layers to interact. -/
def xingUpperRejectBool (P U:Finset ℕ) (Y M R Hmax Wmax:ℕ):Bool :=
  (Nat.primesLE M).sort.any fun p=>
    let E:=Nat.log p M
    (List.range (R+1)).any fun r=>
      let Q:=p^(E-r+1)
      let H:=M/Q
      if 0<r∧r≤(if p=2 then E else E-Nat.log p Y)∧H≤Hmax∧p^r≤Wmax then
        let I:=Finset.Icc 1 H
        let F:=I.filter fun j=>Q*j∈P
        let V:=I.filter fun j=>Q*j∈U
        let D:=Nat.lcmUpto H
        decide ((p^r-(∑ j∈F,D/j)%p^r)%p^r∉xingTopModDP (p^r) (fun j=>D/j) ((V\F).sort (·≤·)))
      else false

theorem xing_upper_reject_sound (A U P:Finset ℕ) (a Y M R Hmax Wmax:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M)
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    xingUpperRejectBool P U Y M R Hmax Wmax=false := by
  unfold xingUpperRejectBool
  rw [List.any_eq_false]
  intro p hp
  have hpr:p.Prime:=(Nat.mem_primesLE.mp (by simpa using hp)).2
  dsimp
  intro hh
  obtain ⟨r,hr,hrtrue⟩:=List.any_eq_true.mp hh
  by_cases hc:0<r∧r≤(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y)∧M/p^(Nat.log p M-r+1)≤Hmax∧p^r≤Wmax
  · rw [if_pos hc] at hrtrue
    have h:=xing_upper_layer_pinned A U P a Y M p r ha hY0 hY hpr hc.1 hc.2.1 hA hAU hPA hpass
    exact (of_decide_eq_true hrtrue) h
  · rw [if_neg hc] at hrtrue
    contradiction

#print axioms xing_upper_reject_sound
end Erdos287
