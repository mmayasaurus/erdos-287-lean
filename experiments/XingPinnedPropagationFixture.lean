import XingPinnedPropagation
open scoped BigOperators
namespace Erdos287
open Classical

/-- A single round of the sound propagation detects contradiction
in the original 108–112 gap problem, without enumerating lists
or testing every arithmetic row explicitly. We certify two
rejection witnesses and the resulting adjacent-pin conflict. -/
theorem xing_pinned_propagation_fixture (A:Finset ℕ)
    (hA:A⊆Finset.Icc 108 112) (hg:gapSafe A 108 112):
    ¬Nat.lcmUpto 112/xingOddLCM 3∣∑ n∈A,Nat.lcmUpto 112/n := by
  let U:=Finset.Icc 108 112
  let P:Finset ℕ:={108,112}
  have hP:P⊆A:=by
    intro n hn
    simp [P] at hn
    exact hn.elim (fun h=>h.symm ▸ hg.1) (fun h=>h.symm ▸ hg.2.1)
  have hrej109:xingCanReject (insert 109 P) U 3 112 10:=by
    refine ⟨109,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    unfold xingRowWeight
    dsimp [P,U]
    decide +kernel
  have hrej110:xingCanReject (insert 110 P) U 3 112 10:=by
    refine ⟨11,1,10,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
    unfold xingRowWeight
    dsimp [P,U]
    decide +kernel
  intro hp
  have h:=xing_propagate_sound A P U 108 3 112 10 (by decide) (by decide) (by decide) (by decide)
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hA hP hg hp
  have h109:109∉A:=fun hn=>(Finset.mem_filter.mp (h.2 hn)).2 hrej109
  have h110:110∉A:=fun hn=>(Finset.mem_filter.mp (h.2 hn)).2 hrej110
  exact (hg.2.2 109 (by decide) (by decide)).elim h109 h110
#print axioms xing_pinned_propagation_fixture
end Erdos287
