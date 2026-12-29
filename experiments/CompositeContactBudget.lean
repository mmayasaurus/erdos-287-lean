import CompositeFiberPowerSaving
import ProperPowerUnionBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 250000

/-- Count roots modulo the entire composite slope, rather than only
its dyadic factor. The fiber bound can be replaced by any sharper estimate. -/
theorem composite_power_contact_budget (A N m j:ℕ) [NeZero A]
    (hj:0<j) (hm:m.Coprime A) (σ:ℤ) (hσ:σ=1∨σ= -1)
    (S:Finset ℕ) (f:ℕ→ℕ)
    (hf:∀ s∈S, f s≤N ∧ (A:ℤ)*s+σ=m*(f s:ℤ)^j) :
    S.card≤(N/A+1)*(2*j)^A.primeFactors.card := by
  let u:(ZMod A)ˣ := ZMod.unitOfCoprime m hm
  let v:(ZMod A)ˣ := if σ=1 then 1 else -1
  let a:(ZMod A)ˣ := u⁻¹*v
  have hv:(v:ZMod A)=(σ:ZMod A):=by
    rcases hσ with rfl|rfl <;> simp [v]
  have ha:(m:ZMod A)*(a:ZMod A)=(σ:ZMod A):=by
    rw [←hv,←ZMod.coe_unitOfCoprime m hm]
    change (u:ZMod A)*((u⁻¹*v:(ZMod A)ˣ):ZMod A)=(v:ZMod A)
    rw [←Units.val_mul,mul_inv_cancel_left]
  exact proper_power_contact_root_budget A N m j _ hm hj a σ hσ ha
    (composite_unit_power_fiber A j hj a) S f hf

theorem composite_bounded_power_contacts (A N K J : ℕ) [NeZero A]
    (T : Finset ℕ) :
    (@Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (N+1), (A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) T).card
      ≤ (2*K*J)*((N/A+1)*(2*J)^A.primeFactors.card) := by
  classical
  let I := (Finset.univ:Finset Bool).product ((Finset.Icc 1 K).product (Finset.Icc 1 J))
  let S : Bool × (ℕ×ℕ) → Finset ℕ := fun i =>
    @Finset.filter ℕ (fun s : ℕ =>∃ r∈Finset.range (N+1), (A:ℤ)*s+(if i.1 then 1 else -1)=i.2.1*(r:ℤ)^i.2.2) (Classical.decPred _) T
  have hI:I.card≤2*K*J:=by simp [I,Finset.card_product,Nat.card_Icc]; ring_nf; omega
  have hsub : @Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (N+1), (A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) T ⊆ I.biUnion S := by
    intro s hs
    obtain ⟨hsT,m,hm,j,hj,sg,r,hr,hc⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
    apply Finset.mem_biUnion.mpr
    refine ⟨(sg,m,j),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hm,hj⟩⟩
    · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsT,r,hr,hc⟩
  have hbig : ∀ i∈I, (S i).card≤(N/A+1)*(2*J)^A.primeFactors.card := by
    rintro ⟨sg,m,j⟩ hi
    have hmj := Finset.mem_product.mp (Finset.mem_product.mp hi).2
    have hj:0<j:=(Finset.mem_Icc.mp hmj.2).1
    have hjJ:j≤J:=(Finset.mem_Icc.mp hmj.2).2
    let σ:ℤ:=if sg then 1 else -1
    have hσ:σ=1∨σ= -1:=by cases sg <;> simp [σ]
    by_cases hneS:(S (sg,m,j)).Nonempty
    · have hr : ∀ s∈S (sg,m,j), ∃ r∈Finset.range (N+1), (A:ℤ)*s+σ=m*(r:ℤ)^j := by
        intro s hs
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs).2
      choose f hf using hr
      let F:ℕ→ℕ:=fun s=>if h:s∈S (sg,m,j) then f s h else 0
      have hF:∀ s∈S (sg,m,j), F s≤N ∧ (A:ℤ)*s+σ=m*(F s:ℤ)^j := by
        intro s hs
        have hh := hf s hs
        simp only [F,dif_pos hs]
        exact ⟨by have := Finset.mem_range.mp hh.1; omega, hh.2⟩
      obtain ⟨s,hs⟩:=hneS
      have hc:(A:ℤ)*s+σ=m*((F s)^j:ℕ) := by push_cast; exact (hF s hs).2
      have hmA:= (multiplier_contact_coprime A s m ((F s)^j) σ hσ hc).1.symm
      exact (composite_power_contact_budget A N m j hj hmA σ hσ (S (sg,m,j)) F hF).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hjJ) _))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hneS]
  have h := finite_contact_union_budget I S (fun _ => (N/A+1)*(2*J)^A.primeFactors.card) hbig
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  exact (Finset.card_le_card hsub).trans (h.trans (Nat.mul_le_mul_right _ hI))
#print axioms composite_power_contact_budget
#print axioms composite_bounded_power_contacts
end Erdos287
