import ContactPeriodBudget
import PrimeTwoLayerEndpointIff
open scoped BigOperators
namespace Erdos287

def highCarrierSupport (I P:Finset ℕ) (Q:ℕ→ℕ) : Finset ℕ :=
  P.biUnion (fun p=>I.filter (fun n=>Q p∣n))

/-- A union of bounded-cofactor high rows contains a bounded
number of sites, independent of the denominator scale. -/
theorem high_carrier_support_card (I P:Finset ℕ) (Q:ℕ→ℕ) (M K:ℕ)
    (hI:∀ n∈I,0<n ∧ n≤M) (hQ:∀ p∈P,0<Q p ∧ M/Q p≤K) :
    (highCarrierSupport I P Q).card≤P.card*K := by
  classical
  unfold highCarrierSupport
  apply (Finset.card_biUnion_le).trans
  calc
    _≤∑ p∈P,K:=by
      apply Finset.sum_le_sum
      intro p hp
      let R:=I.filter (fun n=>Q p∣n)
      have hQ0:0<Q p:=(hQ p hp).1
      have hi:Set.InjOn (fun n:ℕ=>n/Q p) R:=by
        intro n hn m hm he
        have h1:=Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
        have h2:=Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
        change n/Q p=m/Q p at he
        rw [he] at h1
        exact h1.symm.trans h2
      have hsub:R.image (fun n=>n/Q p)⊆Finset.Icc 1 K:=by
        intro n hn
        obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
        obtain ⟨hmI,hmD⟩:=Finset.mem_filter.mp hm
        obtain ⟨hm0,hmM⟩:=hI m hmI
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm0 hmD) hQ0,
          (Nat.div_le_div_right hmM).trans (hQ p hp).2⟩
      have hh:=Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hi] at hh
      simpa using hh
    _=P.card*K:=by simp

/-- The total high-row adjacency burden is controlled by the
sum of coprime contact periods, rather than by all high sites. -/
theorem joint_high_contact_budget (C P:Finset ℕ) (Q:ℕ→ℕ) (d M:ℕ)
    (hd:0<d) (hQ:∀ p∈P,0<Q p ∧ d.Coprime (Q p))
    (hC:∀ n∈C,0<n ∧ n≤M ∧ d∣n)
    (hblock:∀ n∈C,∃ p∈P,Q p∣n-1 ∨ Q p∣n+1) :
    C.card≤∑ p∈P,2*(M/(d*Q p)+1) := by
  classical
  let R:=fun p=>C.filter (fun n=>Q p∣n-1 ∨ Q p∣n+1)
  have hsub:C⊆P.biUnion R:=by
    intro n hn
    obtain ⟨p,hp,h⟩:=hblock n hn
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hn,h⟩⟩
  apply ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro p hp
  exact coprime_contact_period_budget d (Q p) M (R p) hd (hQ p hp).1 (hQ p hp).2
    (fun n hn=>⟨(hC n (Finset.mem_filter.mp hn).1).2.1,(hC n (Finset.mem_filter.mp hn).1).2.2,
      (Finset.mem_filter.mp hn).2.symm⟩) (fun n hn=>(hC n (Finset.mem_filter.mp hn).1).1)
#print axioms high_carrier_support_card
#print axioms joint_high_contact_budget
end Erdos287
