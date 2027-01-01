import XingPinnedTopRow
open scoped BigOperators
namespace Erdos287
open Classical

/-- If pinning an additional possible denominator makes the interval
test fail, that denominator is forbidden. Conversely, if removing it
makes the interval test fail, it is required. Both tests apply to
every maximal prime-power row, not just an ordinary prime. -/
theorem xing_top_pin_omit (A U P:Finset ℕ) (a Y M p e K n:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M)
    (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m)
    (hbad:
      ((∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈insert n P),Nat.lcmUpto K/j)+p-1)/p>
      (∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈U),Nat.lcmUpto K/j)/p):
    n∉A := by
  intro hn
  have hnew:insert n P⊆A:=Finset.insert_subset_iff.mpr ⟨hn,hPA⟩
  exact (not_le_of_gt hbad) (xing_pinned_top_row A U (insert n P) a Y M p e K ha hY0 hY hp he hpY hpM hK hk hKM hA hAU hnew hpass)

theorem xing_top_omit_pin (A U P:Finset ℕ) (a Y M p e K n:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M)
    (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ m∈A,a≤m∧m≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ m∈A,Nat.lcmUpto M/m)
    (hbad:
      ((∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈P),Nat.lcmUpto K/j)+p-1)/p>
      (∑ j∈(Finset.Icc 1 (M/p^e)).filter (fun j=>p^e*j∈U.erase n),Nat.lcmUpto K/j)/p):
    n∈A := by
  by_contra hnot
  have hnew:A⊆U.erase n:=fun m hm=>Finset.mem_erase.mpr ⟨fun h=>hnot (h ▸ hm),hAU hm⟩
  exact (not_le_of_gt hbad) (xing_pinned_top_row A (U.erase n) P a Y M p e K ha hY0 hY hp he hpY hpM hK hk hKM hA hnew hPA hpass)

#print axioms xing_top_pin_omit
#print axioms xing_top_omit_pin
end Erdos287
