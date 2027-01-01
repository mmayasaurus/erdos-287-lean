import XingUpperLayerPropagation
open scoped BigOperators
namespace Erdos287

/-- An explicit failing upper-prefix row is a small replayable
certificate; no full prime enumeration is needed to validate it. -/
theorem xing_upper_layer_certificate (A U P:Finset ℕ) (a Y M p r:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hr:0<r)
    (hrQ:r≤(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y))
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hbad:
      let Q:=p^(Nat.log p M-r+1)
      let H:=M/Q
      let F:=(Finset.Icc 1 H).filter fun j=>Q*j∈P
      let V:=(Finset.Icc 1 H).filter fun j=>Q*j∈U
      let D:=Nat.lcmUpto H
      (p^r-(∑ j∈F,D/j)%p^r)%p^r∉xingTopModDP (p^r) (fun j=>D/j) ((V\F).sort (·≤·))):
    ¬Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n :=
  fun hpass=>hbad (xing_upper_layer_pinned A U P a Y M p r ha hY0 hY hp hr hrQ hA hAU hPA hpass)

/-- Explicit failing rows are also sufficient to force a pin or
omission without replaying the expensive global search. -/
theorem xing_upper_certificate_omit (A U P:Finset ℕ) (a Y M p r n:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hr:0<r)
    (hrQ:r≤(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y))
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n)
    (hbad:
      let Q:=p^(Nat.log p M-r+1)
      let H:=M/Q
      let F:=(Finset.Icc 1 H).filter fun j=>Q*j∈insert n P
      let V:=(Finset.Icc 1 H).filter fun j=>Q*j∈U
      let D:=Nat.lcmUpto H
      (p^r-(∑ j∈F,D/j)%p^r)%p^r∉xingTopModDP (p^r) (fun j=>D/j) ((V\F).sort (·≤·))):
    n∉A := by
  intro hn
  exact xing_upper_layer_certificate A U (insert n P) a Y M p r ha hY0 hY hp hr hrQ hA hAU
    (Finset.insert_subset_iff.mpr ⟨hn,hPA⟩) hbad hpass

theorem xing_upper_certificate_pin (A U P:Finset ℕ) (a Y M p r n:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hr:0<r)
    (hrQ:r≤(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y))
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n)
    (hbad:
      let Q:=p^(Nat.log p M-r+1)
      let H:=M/Q
      let F:=(Finset.Icc 1 H).filter fun j=>Q*j∈P
      let V:=(Finset.Icc 1 H).filter fun j=>Q*j∈U.erase n
      let D:=Nat.lcmUpto H
      (p^r-(∑ j∈F,D/j)%p^r)%p^r∉xingTopModDP (p^r) (fun j=>D/j) ((V\F).sort (·≤·))):
    n∈A := by
  by_contra hn
  have hAU':A⊆U.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun h=>hn (h ▸ hm),hAU hm⟩
  exact xing_upper_layer_certificate A (U.erase n) P a Y M p r ha hY0 hY hp hr hrQ hA hAU' hPA hbad hpass

#print axioms xing_upper_layer_certificate
#print axioms xing_upper_certificate_omit
#print axioms xing_upper_certificate_pin
end Erdos287
