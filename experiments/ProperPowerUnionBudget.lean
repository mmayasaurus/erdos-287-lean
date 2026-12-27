import PowerRootIntervalBudget
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Eliminate the auxiliary target-unit hypothesis: multiplication by
a coprime cofactor is invertible, and a signed contact has unit target. -/
theorem proper_power_contact_two_prime_budget (p l e N m j:ℕ)
    [NeZero (p^e)] [NeZero l] [NeZero (p^e*l)]
    (hp:p.Prime) (hl:l.Prime) (hl2:l≠2) (hne:p≠l)
    (he:0<e) (hj:0<j) (hm:m.Coprime (p^e*l))
    (σ:ℤ) (hσ:σ=1∨σ= -1) (S:Finset ℕ) (f:ℕ→ℕ)
    (hf:∀ s∈S, f s≤N ∧ ((p^e*l:ℕ):ℤ)*s+σ=m*(f s:ℤ)^j) :
    S.card≤(N/(p^e*l)+1)*(2*j*j) := by
  let A:=p^e*l
  let u:(ZMod A)ˣ := ZMod.unitOfCoprime m hm
  let v:(ZMod A)ˣ := if σ=1 then 1 else -1
  let a:(ZMod A)ˣ:=u⁻¹*v
  have hv:(v:ZMod A)=(σ:ZMod A):=by
    rcases hσ with rfl|rfl <;> simp [v]
  have ha:(m:ZMod A)*(a:ZMod A)=(σ:ZMod A):=by
    rw [←hv,←ZMod.coe_unitOfCoprime m hm]
    change (u:ZMod A)*((u⁻¹*v:(ZMod A)ˣ):ZMod A)=(v:ZMod A)
    rw [←Units.val_mul, mul_inv_cancel_left]
  have hR:(Finset.univ.filter (fun x:(ZMod A)ˣ=>x^j=a)).card≤2*j*j := by
    dsimp [A] at *
    by_cases hp2:p=2
    · subst p
      exact dyadic_two_prime_power_fiber_budget l e j hl hl2 hj a
    · exact (odd_two_prime_power_fiber_budget p l e j hp hl hp2 hl2 hne he hj a).trans
        (Nat.mul_le_mul_right j (by omega))
  exact proper_power_contact_root_budget A N m j (2*j*j) hm hj a σ hσ ha hR S f hf

/-- A finite union of contact families costs at most the sum of their
individual root budgets, regardless of duplicated witnesses. -/
theorem finite_contact_union_budget {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (S:ι→Finset ℕ) (B:ι→ℕ)
    (h:∀ i∈I,(S i).card≤B i) :
    (I.biUnion S).card≤∑ i∈I,B i := by
  exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum h)

#print axioms proper_power_contact_two_prime_budget
#print axioms finite_contact_union_budget
end Erdos287

namespace Erdos287
/-- Coarse bound for a whole collection of signed cofactor/exponent
families, in a form suitable for asymptotic estimates. -/
theorem uniform_contact_union_budget {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (S:ι→Finset ℕ) (J K N A:ℕ)
    (hI:I.card≤2*K*J)
    (h:∀ i∈I,(S i).card≤(N/A+1)*(2*J*J)) :
    (I.biUnion S).card≤(2*K*J)*((N/A+1)*(2*J*J)) := by
  have h' := finite_contact_union_budget I S (fun _ => (N/A+1)*(2*J*J)) h
  simp only [Finset.sum_const, nsmul_eq_mul] at h'
  exact h'.trans (Nat.mul_le_mul_right _ hI)

#print axioms uniform_contact_union_budget
end Erdos287

namespace Erdos287
/-- Count all proper-power contact multipliers in any finite candidate set.
The indexing set has two signs, K positive cofactors, J positive exponents.
N bounds the base of every power. -/
theorem all_bounded_power_contacts (p l e N K J:ℕ)
    [NeZero (p^e)] [NeZero l] [NeZero (p^e*l)]
    (hp:p.Prime) (hl:l.Prime) (hl2:l≠2) (hne:p≠l) (he:0<e)
    (T:Finset ℕ) :
    (@Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (N+1), ((p^e*l:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) T).card
      ≤ (2*K*J)*((N/(p^e*l)+1)*(2*J*J)) := by
  classical
  let I := (Finset.univ:Finset Bool).product ((Finset.Icc 1 K).product (Finset.Icc 1 J))
  let S : Bool × (ℕ×ℕ) → Finset ℕ := fun i =>
    @Finset.filter ℕ (fun s : ℕ =>∃ r∈Finset.range (N+1), ((p^e*l:ℕ):ℤ)*s+(if i.1 then 1 else -1)=i.2.1*(r:ℤ)^i.2.2) (Classical.decPred _) T
  have hI:I.card≤2*K*J:=by simp [I,Finset.card_product,Nat.card_Icc]; ring_nf; omega
  have hsub : @Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (N+1), ((p^e*l:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) T ⊆ I.biUnion S := by
    intro s hs
    obtain ⟨hsT,m,hm,j,hj,sg,r,hr,hc⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
    apply Finset.mem_biUnion.mpr
    refine ⟨(sg,m,j),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hm,hj⟩⟩
    · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsT,r,hr,hc⟩
  refine (Finset.card_le_card hsub).trans (uniform_contact_union_budget I S J K N (p^e*l) hI ?_)
  rintro ⟨sg,m,j⟩ hi
  have hmj := Finset.mem_product.mp (Finset.mem_product.mp hi).2
  have hj:0<j:=(Finset.mem_Icc.mp hmj.2).1
  have hjJ:j≤J:=(Finset.mem_Icc.mp hmj.2).2
  let σ:ℤ:=if sg then 1 else -1
  have hσ:σ=1∨σ= -1:=by cases sg <;> simp [σ]
  by_cases hneS:(S (sg,m,j)).Nonempty
  · have hr : ∀ s∈S (sg,m,j), ∃ r∈Finset.range (N+1), ((p^e*l:ℕ):ℤ)*s+σ=m*(r:ℤ)^j := by
      intro s hs
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs).2
    choose f hf using hr
    let F:ℕ→ℕ:=fun s=>if h:s∈S (sg,m,j) then f s h else 0
    have hF:∀ s∈S (sg,m,j), F s≤N ∧ ((p^e*l:ℕ):ℤ)*s+σ=m*(F s:ℤ)^j := by
      intro s hs
      have hh := hf s hs
      simp only [F,dif_pos hs]
      exact ⟨by have := Finset.mem_range.mp hh.1; omega, hh.2⟩
    obtain ⟨s,hs⟩:=hneS
    have hc:((p^e*l:ℕ):ℤ)*s+σ=m*((F s)^j:ℕ) := by push_cast; exact (hF s hs).2
    have hmA:= (multiplier_contact_coprime (p^e*l) s m ((F s)^j) σ hσ hc).1.symm
    have hB := proper_power_contact_two_prime_budget p l e N m j hp hl hl2 hne he hj hmA σ hσ (S (sg,m,j)) F hF
    exact hB.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hjJ) hjJ))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hneS]

#print axioms all_bounded_power_contacts
end Erdos287

namespace Erdos287
/-- Every genuine proper power no larger than M has base ≤√M and
exponent ≤ floor(log₂ M). -/
theorem bounded_proper_power_parameters (M r j:ℕ) (hr:2≤r) (hj:2≤j)
    (h:r^j≤M) : r≤M.sqrt ∧ j≤Nat.log 2 M := by
  constructor
  · exact Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right (by omega) hj).trans h)
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hr _).trans h)

/-- Uniform count of all multipliers having a proper-power contact at most M,
with each signed contact cofactor at most K. -/
theorem all_proper_power_contacts_below (p l e M K:ℕ)
    [NeZero (p^e)] [NeZero l] [NeZero (p^e*l)]
    (hp:p.Prime) (hl:l.Prime) (hl2:l≠2) (hne:p≠l) (he:0<e)
    (T:Finset ℕ) (S:Finset ℕ) (hS:S⊆T)
    (h:∀ s∈S, ∃ m j r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤j ∧ 2≤r ∧ r^j≤M ∧
      ((p^e*l:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) :
    S.card≤(2*K*(Nat.log 2 M))*((M.sqrt/(p^e*l)+1)*(2*(Nat.log 2 M)*(Nat.log 2 M))) := by
  classical
  let B := @Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 (Nat.log 2 M),
      ∃ sg:Bool, ∃ r∈Finset.range (M.sqrt+1), ((p^e*l:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j)
      (Classical.decPred _) T
  have hs:S⊆B:=by
    intro s hs
    obtain ⟨m,j,r,sg,hm,hmK,hj,hr,hpow,hcontact⟩:=h s hs
    obtain ⟨hrN,hjJ⟩:=bounded_proper_power_parameters M r j hr hj hpow
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hS hs,m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,
      j,Finset.mem_Icc.mpr ⟨by omega,hjJ⟩,sg,r,Finset.mem_range.mpr (by omega),hcontact⟩
  exact (Finset.card_le_card hs).trans (all_bounded_power_contacts p l e M.sqrt K (Nat.log 2 M) hp hl hl2 hne he T)

#print axioms bounded_proper_power_parameters
#print axioms all_proper_power_contacts_below
end Erdos287
