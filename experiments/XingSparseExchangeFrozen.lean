import XingEqualMassSplitCountRow
import XingEqualRowBidirectional
import XingShortExchangeDifference
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A missing log-height row has the same mass in both patterns,
independent of their gap geometry. -/
theorem xing_sparse_exchange_row_frozen (A B U:Finset ℕ) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H)
    (hpos:((A\B).filter (fun n=>p^e∣n)).card*Nat.lcmUpto H<p)
    (hneg:((B\A).filter (fun n=>p^e∣n)).card*Nat.lcmUpto H<p)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hsmall:((A\B).filter (fun n=>p^e∣n)).card≤1)
    (hsmall':((B\A).filter (fun n=>p^e∣n)).card≤1):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) := by
  intro n hn hd
  by_contra hne
  let R:=U.filter (fun n=>p^e∣n)
  have hmass:=xing_equal_mass_split_count_row A B U M K p e H hp he hA hB hU hK hH hpos hneg hgrid
  have hUpos:∀ n∈A∪B,0<n:=fun n hn=>(hU n (Finset.union_subset hA hB hn)).1
  obtain ⟨⟨x,hx,hxa,hxb⟩,⟨y,hy,hyb,hya⟩⟩:=xing_equal_row_bidirectional A B R hUpos hmass
    ⟨n,Finset.mem_filter.mpr ⟨hn,hd⟩,hne⟩
  let X:=(A\B).filter (fun n=>p^e∣n)
  let Y:=(B\A).filter (fun n=>p^e∣n)
  have hxX:x∈X:=Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxa,hxb⟩,(Finset.mem_filter.mp hx).2⟩
  have hyY:y∈Y:=Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyb,hya⟩,(Finset.mem_filter.mp hy).2⟩
  have hX:X={x}:=by
    apply Finset.Subset.antisymm
    · intro z hz
      exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hsmall) z hz x hxX)
    · exact Finset.singleton_subset_iff.mpr hxX
  have hY:Y={y}:=by
    apply Finset.Subset.antisymm
    · intro z hz
      exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hsmall') z hz y hyY)
    · exact Finset.singleton_subset_iff.mpr hyY
  have hXd:(A∩R)\(B∩R)=X:=by
    ext z
    simp [X,R]
    constructor
    · tauto
    · have hh:z∈A→z∈U:=fun hz=>hA hz
      tauto
  have hYd:(B∩R)\(A∩R)=Y:=by
    ext z
    simp [Y,R]
    constructor
    · tauto
    · have hh:z∈B→z∈U:=fun hz=>hB hz
      tauto
  have hcommon:(A∩R)∩(B∩R)=(B∩R)∩(A∩R):=Finset.inter_comm _ _
  have hsa:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=A∩R) (s₂:=B∩R))
  have hsb:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=B∩R) (s₂:=A∩R))
  have haeq:(A∩R)\((A∩R)∩(B∩R))=(A∩R)\(B∩R):=by ext z;simp;tauto
  have hbeq:(B∩R)\((B∩R)∩(A∩R))=(B∩R)\(A∩R):=by ext z;simp;tauto
  rw [haeq,hXd,hX,Finset.sum_singleton] at hsa
  rw [hbeq,hYd,hY,Finset.sum_singleton,←hcommon] at hsb
  have heq:(1:ℚ)/x=(1:ℚ)/y:=by linarith
  have hx0:(0:ℚ)<x:=by exact_mod_cast (hU x (Finset.mem_filter.mp hx).1).1
  have hy0:(0:ℚ)<y:=by exact_mod_cast (hU y (Finset.mem_filter.mp hy).1).1
  have hxy:x=y:=by
    have hh:((x:ℚ))=(y:ℚ):=by
      field_simp at heq
      linarith
    exact_mod_cast hh
  exact hxb (hxy.symm ▸ hyb)
#print axioms xing_sparse_exchange_row_frozen
end
end Erdos287
