import OneSidedPrimeContact
open scoped BigOperators
namespace Erdos287

/-- The optional row numerator lies in a closed interval; if that
interval cannot reach the next multiple of p, no completion works. -/
theorem forced_row_target_interval (p T L H Y:ℕ)
    (hp:0<p) (hlo:L≤Y) (hhi:Y≤H) (h: p∣T+Y) :
    (T+L+p-1)/p≤(T+H)/p := by
  obtain ⟨k,hk⟩:=h
  have h₁:(T+L+p-1)/p≤k:=by
    apply (Nat.div_le_iff_le_mul_add_pred hp).2
    omega
  have h₂:k≤(T+H)/p:=(Nat.le_div_iff_mul_le hp).2 (by rw [Nat.mul_comm k p]; omega)
  exact h₁.trans h₂

/-- Complementary numerator bound requires just a sum over
available optional cofactors, not enumeration of their subsets. -/
theorem forced_row_num_bound (p D:ℕ) (F U S:Finset ℕ)
    (hp:0<p) (hF:F⊆S) (hS:S⊆F∪U)
    (hpass:p∣∑ c∈S,D/c)
    (hbad:(∑ c∈F,D/c+p-1)/p >
      ((∑ c∈F,D/c)+(∑ c∈U,D/c))/p) : False := by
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
  have hsub:S\F⊆U:=by
    intro c hc
    obtain ⟨hsc,hn⟩:=Finset.mem_sdiff.mp hc
    exact (Finset.mem_union.mp (hS hsc)).resolve_left hn
  have hh:=Finset.sum_le_sum_of_subset (f:=fun c:ℕ=>D/c) hsub
  rw [←hpart,Finset.sum_union hd] at hpass
  have h:=forced_row_target_interval p (∑ c∈F,D/c) 0 (∑ c∈U,D/c) (∑ c∈S\F,D/c) hp (Nat.zero_le _) hh hpass
  simp only [Nat.add_zero] at h
  omega

/-- Required residue after subtracting a forced numerator. -/
theorem forced_row_residue_lower (p T Y:ℕ) (hp:0<p) (h:p∣T+Y) :
    (p-T%p)%p≤Y := by
  have hmod:(T+Y)%p=0:=Nat.dvd_iff_mod_eq_zero.mp h
  have he:(T%p+Y%p)%p=0:=by rwa [Nat.add_mod] at hmod
  have hT:=Nat.mod_lt T hp
  have hY:=Nat.mod_lt Y hp
  have hh:T%p+Y%p=0 ∨ T%p+Y%p=p:=by
    obtain ⟨k,hk⟩:=Nat.dvd_iff_mod_eq_zero.mpr he
    by_cases hk0:k=0
    · left; simp [hk0] at hk; omega
    · right
      have hk1:k=1:=by
        by_contra! hne
        have h2:2≤k:=by omega
        have hh:=Nat.mul_le_mul_left p h2
        omega
      simpa [hk1] using hk
  rcases hh with hh|hh
  · have hT0:T%p=0:=by omega
    simp [hT0]
  · have heq:p-T%p=Y%p:=by omega
    rw [heq,Nat.mod_mod]
    exact Nat.mod_le _ _
#print axioms forced_row_target_interval
#print axioms forced_row_num_bound
#print axioms forced_row_residue_lower
end Erdos287
