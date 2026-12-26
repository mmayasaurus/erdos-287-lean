import DyadicRepairSelection
open scoped BigOperators
namespace Erdos287

/-- Once some low binary digits are clear, the remaining digits
can be repaired using representatives from just the remaining layers. -/
theorem offset_binary_repair (s e:ℕ) (w:ℕ→ℤ) (N:ℤ)
    (hN:(2:ℤ)^s∣N)
    (hw:∀ k<e,(2:ℤ)^(s+k)∣w k ∧ ¬(2:ℤ)^(s+k+1)∣w k) :
    ∃ T⊆Finset.range e,(2:ℤ)^(s+e)∣N-∑ k∈T,w k := by
  let P:ℤ:=2^s
  have hP:P≠0:=by positivity
  have hPpos:0<P:=by positivity
  have hwd (k:ℕ) (hk:k<e):P∣w k:=by
    apply dvd_trans (b:=(2:ℤ)^(s+k)) _ (hw k hk).1
    rw [pow_add]
    exact dvd_mul_right _ _
  have he (k:ℕ) (hk:k<e):w k=(w k/P)*P:= (Int.ediv_mul_cancel (hwd k hk)).symm
  have hweights:∀ k<e,(2:ℤ)^k∣w k/P ∧ ¬(2:ℤ)^(k+1)∣w k/P:=by
    intro k hk
    constructor
    · obtain ⟨z,hz⟩:=(hw k hk).1
      use z
      apply mul_right_cancel₀ hP
      rw [←he k hk,hz,pow_add]
      ring
    · intro h
      obtain ⟨z,hz⟩:=h
      apply (hw k hk).2
      use z
      rw [he k hk,hz,show s+k+1=s+(k+1) by omega,pow_add]
      ring
  obtain ⟨T,hT,hd⟩:=binary_repair_subsets e (fun k=>w k/P) (N/P) hweights
  refine ⟨T,hT,?_⟩
  obtain ⟨z,hz⟩:=hd
  use z
  have hs:∑ k∈T,w k=(∑ k∈T,w k/P)*P:=by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k hk=>he k (Finset.mem_range.mp (hT hk)))
  have hNe:N=(N/P)*P:=(Int.ediv_mul_cancel hN).symm
  rw [hs,hNe,←sub_mul,hz,pow_add]
  ring
#print axioms offset_binary_repair
end Erdos287
