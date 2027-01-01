import XingBothContactInsertion
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Sufficient conditions for exact sum one by protected insertions.
The residual grid alignment follows from the high arithmetic quotient,
rather than an assumed supplied numerator. -/
theorem xing_insertion_quotient (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B E O:Finset ℕ,∀ a b:ℕ,
      2^y≤b→B.card≤2^(5*h/2-1)→0<a→a≤b→a∉E→b∉E→
      (∀ n∈E,n%2=0)→(∀ n∈O,n%2=1)→
      (∀ n∈O,n-1∉E∧n+1∉E∧n≠a∧n≠b)→
      let Q:=xingOddLCM (2^y)
      let A:=xingParityBaseline a b E
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      (∀ n∈S,a<n∧n<b∧n∉O∧n-1∉E∧n+1∉E)→
      Nat.lcmUpto b/Q∣∑ n∈A,Nat.lcmUpto b/n→
      0<1-(∑ n∈A,(1:ℚ)/n)→
      (∑ n∈S,(1:ℚ)/n)/4≤1-(∑ n∈A,(1:ℚ)/n)→
      1-(∑ n∈A,(1:ℚ)/n)≤3*(∑ n∈S,(1:ℚ)/n)/4→
      ∃ T⊆S,gapSafe (A∪T) a b ∧ Disjoint (A∪T) O∧∑ n∈A∪T,(1:ℚ)/n=1 := by
  filter_upwards [xing_both_contact_insertion k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B E O a b hyb hB ha0 hab ha hb hE hO hcontact
  dsimp
  let Q:=xingOddLCM (2^y)
  let A:=xingParityBaseline a b E
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
  intro hS hp hpos hlo hhi
  have hA:∀ n∈A,0<n∧n≤b:=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · have hh:=Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      omega
    · have hh:=Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      omega
  obtain ⟨r,hr⟩:=(xing_residual_iff_quotient A (2^y) b hyb hA).2 hp
  have hQ:(0:ℚ)<Q:=by exact_mod_cast xing_odd_lcm_pos (2^y)
  have hr0:0<r:=by
    rw [hr] at hpos
    have hh:0<(r:ℚ):=(div_pos_iff.mp hpos).resolve_right (fun h=>by linarith [h.2]) |>.1
    exact_mod_cast hh
  have hrnat:0<r.toNat:=by omega
  have he:1-(∑ n∈A,(1:ℚ)/n)=(r.toNat:ℚ)/Q:=by
    rw [hr]
    exact congrArg (fun x:ℚ=>x/(Q:ℚ)) (by exact_mod_cast (Int.toNat_of_nonneg hr0.le).symm)
  exact hs J hJ hJb hJL B E O a b r.toNat 1 hB hab ha hb hE hO hcontact hS hrnat
    (hlo.trans_eq he) (he.symm.trans_le hhi) (by linarith)

#print axioms xing_insertion_quotient
end Erdos287
