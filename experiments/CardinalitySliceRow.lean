import ForcedRowTargetTransfer
open scoped BigOperators
namespace Erdos287

/-- A family of optional cardinality envelopes rejects all subsets
using one interval per cardinality, without enumerating masks. -/
theorem cardinality_sliced_row (p D:ℕ) (F U S:Finset ℕ)
    (L H:ℕ→ℕ) (hp:0<p) (hF:F⊆S) (hS:S⊆F∪U)
    (hlo:∀ T⊆U,L T.card≤∑ c∈T,D/c)
    (hhi:∀ T⊆U,(∑ c∈T,D/c)≤H T.card)
    (hbad:∀ k≤U.card,((∑ c∈F,D/c)+L k+p-1)/p>
      ((∑ c∈F,D/c)+H k)/p)
    (hpass:p∣∑ c∈S,D/c) : False := by
  classical
  have hpart:F∪(S\F)=S:=by
    ext c
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · tauto
    · intro h
      by_cases hf:c∈F
      · exact Or.inl hf
      · exact Or.inr ⟨h,hf⟩
  have hd:Disjoint F (S\F):=Finset.disjoint_left.mpr (fun c hc h=> (Finset.mem_sdiff.mp h).2 hc)
  have hsub:S\F⊆U:=fun c hc=>(Finset.mem_union.mp (hS (Finset.mem_sdiff.mp hc).1)).resolve_left (Finset.mem_sdiff.mp hc).2
  rw [←hpart,Finset.sum_union hd] at hpass
  have hc:=forced_row_target_interval p (∑ c∈F,D/c) (L (S\F).card) (H (S\F).card)
    (∑ c∈S\F,D/c) hp (hlo _ hsub) (hhi _ hsub) hpass
  exact (not_le_of_gt (hbad _ (Finset.card_le_card hsub))) hc

/-- A generic lower certificate for a k-site optional weight sum:
charge baseline t for every site, minus the total deficits below t
across the entire available set. -/
theorem cardinality_lower_threshold (T U:Finset ℕ) (w:ℕ→ℕ) (t:ℕ)
    (hT:T⊆U) : T.card*t≤(∑ c∈T,w c)+(∑ c∈U,(t-w c)) := by
  have hh:∑ c∈T,t≤∑ c∈T,(w c+(t-w c)):=Finset.sum_le_sum (fun c hc=>by omega)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hh
  change T.card*t≤(∑ c∈T,w c)+(∑ c∈T,(t-w c)) at hh
  have hsub:=Finset.sum_le_sum_of_subset (f:=fun c=>t-w c) hT
  omega

/-- A generic upper threshold certificate for a k-site optional weight
sum. With t chosen at the k-th order statistic these certificates
recover the exact sorted-extrema envelope. -/
theorem cardinality_upper_threshold (T U:Finset ℕ) (w:ℕ→ℕ) (t:ℕ)
    (hT:T⊆U) : (∑ c∈T,w c)≤T.card*t+(∑ c∈U,(w c-t)) := by
  have hh:∑ c∈T,w c≤∑ c∈T,(t+(w c-t)):=Finset.sum_le_sum (fun c hc=>by omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  change (∑ c∈T,w c)≤T.card*t+(∑ c∈T,(w c-t)) at hh
  have hsub:=Finset.sum_le_sum_of_subset (f:=fun c=>w c-t) hT
  omega

/-- Chosen thresholds for each cardinality are checked only once,
and the two bounds apply to every actual subset. -/
theorem cardinality_slice_thresholds (p D:ℕ) (F U S:Finset ℕ)
    (l h:ℕ→ℕ) (hp:0<p) (hF:F⊆S) (hS:S⊆F∪U)
    (hbad:∀ k≤U.card,((∑ c∈F,D/c)+(k*l k-∑ c∈U,(l k-D/c))+p-1)/p>
      ((∑ c∈F,D/c)+k*h k+∑ c∈U,(D/c-h k))/p)
    (hpass:p∣∑ c∈S,D/c) : False := by
  apply cardinality_sliced_row p D F U S (fun k=>k*l k-∑ c∈U,(l k-D/c))
    (fun k=>k*h k+∑ c∈U,(D/c-h k)) hp hF hS
  · intro T hT
    have hh:=cardinality_lower_threshold T U (fun c=>D/c) (l T.card) hT
    omega
  · intro T hT
    exact cardinality_upper_threshold T U (fun c=>D/c) (h T.card) hT
  · intro k hk
    have hh:=hbad k hk
    simpa [Nat.add_assoc] using hh
  · exact hpass

#print axioms cardinality_sliced_row
#print axioms cardinality_lower_threshold
#print axioms cardinality_upper_threshold
#print axioms cardinality_slice_thresholds
end Erdos287
