module
public import CutLifetimeGraph
@[expose] public section
namespace Erdos287
/-- The dense prefix 3,5,6,7 has remaining mass 11/70. Each
active prime 5 or 7 independently has a future carrier <=14
whose mass fits, but the two distinct required carriers together
cost at least 1/10+1/14=6/35>11/70. -/
theorem cut_dense_prefix_joint_obstruction (B : List Nat)
    (hB : ∀ d∈B,7<d ∧ d≤14)
    (hs : unitSum ([3,5,6,7]++B)=1) : False := by
  have hfloor := future_carrier_weighted_floor [3,5,6,7] B [5,7] 14
    (fun q=>if q=5 then 10 else 14)
    (fun d hd=>⟨by have := (hB d hd).1;omega,(hB d hd).2⟩)
    hs
    (by intro q hq
        simp at hq
        rcases hq with rfl|rfl
        · exact ⟨5,1,by decide,by decide,by decide,by decide +kernel⟩
        · exact ⟨7,1,by decide,by decide,by decide,by decide +kernel⟩)
    (by decide)
    (by decide +kernel)
    (by intro q hq d hd hdiv
        have hb := hB d hd
        simp at hq
        rcases hq with rfl|rfl
        · simp
          obtain ⟨k,hk⟩ := hdiv
          omega
        · simp
          exact hb.2)
  rw [unitSum_append] at hs
  have hp : unitSum [3,5,6,7]=(59:Rat)/70 := by decide +kernel
  rw [hp] at hs
  have hmass : unitSum (([5,7]:List Nat).map (fun q=>if q=5 then 10 else 14))=(6:Rat)/35 := by decide +kernel
  rw [hmass] at hfloor
  linarith

#print axioms cut_dense_prefix_joint_obstruction
end Erdos287

namespace Erdos287
/-- Each prime has multiple possible future carriers (5:10,15,20;
7:14,21), and each can be afforded alone, but not both together. -/
theorem cut_multi_carrier_joint_obstruction (B : List Nat)
    (hB : ∀ d∈B,7<d ∧ d≤21)
    (hs : unitSum ([3,4,5,7]++B)=1) : False := by
  have hfloor := future_carrier_weighted_floor [3,4,5,7] B [5,7] 21
    (fun q=>if q=5 then 20 else 21)
    (fun d hd=>⟨by have := (hB d hd).1;omega,(hB d hd).2⟩)
    hs
    (by intro q hq
        simp at hq
        rcases hq with rfl|rfl
        · exact ⟨5,1,by decide,by decide,by decide,by decide +kernel⟩
        · exact ⟨7,1,by decide,by decide,by decide,by decide +kernel⟩)
    (by decide)
    (by decide +kernel)
    (by intro q hq d hd hdiv
        have hb := hB d hd
        simp at hq
        rcases hq with rfl|rfl
        · simp
          obtain ⟨k,hk⟩ := hdiv
          omega
        · simp
          exact hb.2)
  rw [unitSum_append] at hs
  have hp : unitSum [3,4,5,7]=(389:Rat)/420 := by decide +kernel
  rw [hp] at hs
  have hmass : unitSum (([5,7]:List Nat).map (fun q=>if q=5 then 20 else 21))=(41:Rat)/420 := by decide +kernel
  rw [hmass] at hfloor
  linarith

#print axioms cut_multi_carrier_joint_obstruction
end Erdos287
