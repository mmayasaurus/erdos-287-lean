import XingPinnedTopRow
import XingLCMTopShortRow
open scoped BigOperators
namespace Erdos287
/-- Prime 109 and the short prime-37 multiple 111 are forbidden, so
110 is forced by the gap rule. The 11-row then has a nonzero
numerator modulo 11. This proves an actual coupled exclusion. -/
theorem xing_pinned_108_112 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 108 112) (hg:gapSafe A 108 112):
    ¬Nat.lcmUpto 112/xingOddLCM 3∣∑ n∈A,Nat.lcmUpto 112/n := by
  intro hpass
  have hpos:∀ n∈A,0<n∧n≤112:=fun n hn=>⟨by have :=(Finset.mem_Icc.mp (hA hn)).1;omega,(Finset.mem_Icc.mp (hA hn)).2⟩
  have h109:109∉A:=by
    intro h
    exact xing_lcm_top_short_row A 3 112 109 1 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hpos (by decide) hpass 109 h (by decide)
  have h111:111∉A:=by
    intro h
    exact xing_lcm_top_short_row A 3 112 37 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hpos (by decide) hpass 111 h (by decide)
  have h110:110∈A:=(hg.2.2 109 (by decide) (by decide)).resolve_left h109
  have hU:A⊆({108,110,112}:Finset ℕ):=by
    intro n hn
    have hi:=Finset.mem_Icc.mp (hA hn)
    have hn109:n≠109:=fun h=>h109 (h ▸ hn)
    have hn111:n≠111:=fun h=>h111 (h ▸ hn)
    simp;omega
  have hP:({110}:Finset ℕ)⊆A:=Finset.singleton_subset_iff.mpr h110
  have H:=xing_pinned_top_row A {108,110,112} {110} 108 3 112 11 1 10 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun n hn=>Finset.mem_Icc.mp (hA hn)) hU hP hpass
  have hbad:¬((∑ j∈(Finset.Icc 1 (112/11^1)).filter (fun j=>11^1*j∈({110}:Finset ℕ)),Nat.lcmUpto 10/j)+11-1)/11≤
      (∑ j∈(Finset.Icc 1 (112/11^1)).filter (fun j=>11^1*j∈({108,110,112}:Finset ℕ)),Nat.lcmUpto 10/j)/11:=by decide +kernel
  exact hbad H

#print axioms xing_pinned_108_112
end Erdos287
