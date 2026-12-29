import CompositeContactBudget
import ProperPowerRelativeBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 300000
/-- The complete-slope root budget applies to every bounded-exponent
contact without assuming the cofactor is coprime in advance. -/
theorem composite_small_exponent_contacts (A M K J:ℕ) [NeZero A]
    (S:Finset ℕ)
    (h:∀ s∈S, ∃ m j r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤j ∧ j≤J ∧ 2≤r ∧ r^j≤M ∧
      (A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) :
    S.card≤(2*K*J)*((M.sqrt/A+1)*(2*J)^A.primeFactors.card) := by
  classical
  have he : @Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (M.sqrt+1), (A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) S = S := by
    apply (@Finset.filter_eq_self ℕ _ (Classical.decPred _) S).mpr
    intro s hs
    obtain ⟨m,j,r,sg,hm,hmK,hj,hjJ,hr,hpow,hc⟩ := h s hs
    have hrN := (bounded_proper_power_parameters M r j hr hj hpow).1
    exact ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,j,Finset.mem_Icc.mpr ⟨by omega,hjJ⟩,
      sg,r,Finset.mem_range.mpr (by omega),hc⟩
  have hb := composite_bounded_power_contacts A M.sqrt K J S
  rwa [he] at hb

/-- Exponents above any fixed cutoff have few possible bases, so
their contacts can be bounded with no modular root estimate. -/
theorem large_exponent_contact_budget (A M K J N:ℕ) (hA:0<A)
    (hroot:∀ r:ℕ, r^(J+1)≤M → r≤N)
    (S:Finset ℕ)
    (h:∀ s∈S, ∃ m j r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤j ∧ J<j ∧ 2≤r ∧ r^j≤M ∧
      (A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) :
    S.card≤2*K*(Nat.log 2 M)*(N+1) := by
  classical
  let I := (Finset.univ : Finset Bool).product
    ((Finset.Icc 1 K).product ((Finset.Icc 1 (Nat.log 2 M)).product (Finset.range (N+1))))
  have hW : ∀ s∈S, ∃ z∈I, (A:ℤ)*s+(if z.1 then 1 else -1)=z.2.1*(z.2.2.2:ℤ)^z.2.2.1 := by
    intro s hs
    obtain ⟨m,j,r,sg,hm,hmK,hj,hjJ,hr,hpow,hc⟩ := h s hs
    have hjlog := (bounded_proper_power_parameters M r j hr hj hpow).2
    have hN := hroot r ((Nat.pow_le_pow_right (by omega) (by omega : J+1≤j)).trans hpow)
    refine ⟨(sg,m,j,r),?_,hc⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm,hmK⟩,Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.le_trans (by decide : 1≤2) hj,hjlog⟩,Finset.mem_range.mpr (Nat.lt_succ_of_le hN)⟩⟩⟩
  choose F hF using hW
  let G : ℕ → Bool × (ℕ × (ℕ × ℕ)) := fun s => if hs:s∈S then F s hs else (false,0,0,0)
  have hG : ∀ s∈S, G s∈I ∧ (A:ℤ)*s+(if (G s).1 then 1 else -1)=(G s).2.1*((G s).2.2.2:ℤ)^(G s).2.2.1 := by
    intro s hs
    simpa only [G,dif_pos hs] using hF s hs
  have hinj : Set.InjOn G (↑S : Set ℕ) := by
    intro s hs t ht he
    have h1 := (hG s hs).2
    have h2 := (hG t ht).2
    rw [he] at h1
    have hh : (A:ℤ)*s = (A:ℤ)*t := by linarith
    exact Nat.eq_of_mul_eq_mul_left hA (by exact_mod_cast hh)
  have hb := Finset.card_le_card_of_injOn G (fun s hs => (hG s hs).1) hinj
  calc
    _ ≤ I.card := hb
    _ = _ := by simp [I,Finset.card_product,Nat.card_Icc];ring
#print axioms composite_small_exponent_contacts
#print axioms large_exponent_contact_budget
end Erdos287
