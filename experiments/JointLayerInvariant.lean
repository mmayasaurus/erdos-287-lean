import JointActualExactDigitStep
import MaxLayerInduction
import JointHighMaskStart
open scoped BigOperators
namespace Erdos287

/-- Each lower correction has a unique watched prime valuation,
and cannot collide with any previous correction from a larger
valuation or different watched prime. -/
def exactWatchedLayer (P:Finset ℕ) (n p j:ℕ) : Prop :=
    p∈P ∧ 0<j ∧ n.factorization p=j ∧ ∀ q∈P,q≠p→¬q∣n

theorem exact_layer_not_high (P:Finset ℕ) (h:ℕ→ℕ) (I:Finset ℕ)
    (n p j:ℕ) (hp:∀ q∈P,q.Prime ∧ 0<h q)
    (hn:0<n) (hl:exactWatchedLayer P n p j) (hj:j<h p) :
    n∉highCarrierSupport I P (fun q=>q^h q) := by
  intro hh
  obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp hh
  have hdiv:q^h q∣n:=(Finset.mem_filter.mp hnq).2
  by_cases he:q=p
  · subst q
    have hh:=((hp p hq).1.pow_dvd_iff_le_factorization hn.ne').mp hdiv
    have hval:=hl.2.2.1
    omega
  · exact hl.2.2.2 q hq he (dvd_trans (dvd_pow_self _ (hp q hq).2.ne') hdiv)

theorem exact_layer_unique (P:Finset ℕ) (n p j q k:ℕ)
    (hp:∀ q∈P,q.Prime) (hn:0<n)
    (h1:exactWatchedLayer P n p j) (h2:exactWatchedLayer P n q k) :
    p=q ∧ j=k := by
  have hpq:p=q:=by
    by_contra h
    have hd:q∣n:=((hp q h2.1).dvd_iff_one_le_factorization hn.ne').mpr (by
      have hh:=h2.2.2.1
      have hk:=h2.2.1
      omega)
    exact h1.2.2.2 q h2.1 (Ne.symm h) hd
  subst q
  exact ⟨rfl,h1.2.2.1.symm.trans h2.2.2.1⟩

/-- Distinct positive prime powers of different prime bases
cannot coincide; this is what justifies a strict layer ordering. -/
theorem distinct_prime_power (p q i j:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hne:p ≠ q) (hi:0 < i) (hj:0 < j) : p^i ≠ q^j := by
  intro he
  have hd:p∣q^j:=he ▸ dvd_pow_self p hi.ne'
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

/-- Processed layer domain, indexed by prime and positive valuation. -/
def processedLayerSet (P:Finset ℕ) (h k:ℕ→ℕ) : Finset (ℕ×ℕ) :=
  P.biUnion (fun p=>(Finset.Ioo (k p) (h p)).image (fun j=>(p,j)))

theorem processed_layer_mem (P:Finset ℕ) (h k:ℕ→ℕ) (p j:ℕ) :
    (p,j)∈processedLayerSet P h k ↔ p∈P ∧ k p<j ∧ j<h p := by
  constructor
  · intro hmem
    obtain ⟨q,hq,hj⟩:=Finset.mem_biUnion.mp hmem
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hj
    have hqp:q=p:=congrArg Prod.fst he
    have hij:i=j:=congrArg Prod.snd he
    subst q;subst i
    exact ⟨hq,(Finset.mem_Ioo.mp hi).1,(Finset.mem_Ioo.mp hi).2⟩
  · rintro ⟨hp,hlo,hhi⟩
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨j,Finset.mem_Ioo.mpr ⟨hlo,hhi⟩,rfl⟩⟩

/-- Decrementing a maximal remaining exponent adds one processed
layer and maintains strict physical separation of processed from
unprocessed powers. -/
theorem processed_layer_order_step (P:Finset ℕ) (h k:ℕ→ℕ)
    (hp:∀ q∈P,q.Prime) (hk:∀ q∈P,k q<h q)
    (hord:∀ q∈P,∀ i:ℕ, k q < i → i < h q → ∀ r∈P,∀ j:ℕ,0<j → j≤k r → r^j<q^i)
    (p:ℕ) (hpP:p∈P) (hk0:0<k p)
    (hmax:∀ q∈P,0<k q→q^k q≤p^k p) :
    let k':=Function.update k p (k p-1)
    (∀ q∈P,k' q<h q) ∧
    (∀ q∈P,∀ i:ℕ,k' q < i → i < h q → ∀ r∈P,∀ j:ℕ,0<j → j≤k' r → r^j<q^i) := by
  classical
  dsimp only
  let k':=Function.update k p (k p-1)
  have hk'le:∀ q,k' q≤k q:=by
    intro q
    by_cases h:q=p
    · subst q;simp [k']
    · simp [k',Function.update_of_ne h]
  refine ⟨fun q hq=>(hk'le q).trans_lt (hk q hq),?_⟩
  intro q hq i hi hhi r hr j hj hjk
  change k' q < i at hi
  change j≤k' r at hjk
  by_cases hh:k q < i
  · exact hord q hq i hh hhi r hr j hj (hjk.trans (hk'le r))
  · have hqp:q=p:=by
      by_contra h
      have he:k' q=k q:=Function.update_of_ne h _ _
      omega
    subst q
    have hh':i=k p:=by
      have he:k' p=k p-1:=Function.update_self _ _ _
      omega
    subst i
    by_cases hrp:r=p
    · subst r
      have he:k' p=k p-1:=Function.update_self _ _ _
      exact Nat.pow_lt_pow_right (hp p hr).one_lt (by omega)
    · have hkj:0<k r:=by have :=hk'le r;omega
      have hle:r^j≤p^k p:=(Nat.pow_le_pow_right (hp r hr).pos (hjk.trans (hk'le r))).trans (hmax r hr hkj)
      exact lt_of_le_of_ne hle (distinct_prime_power r p j (k p) (hp r hr) (hp p hpP) hrp hj hk0)
#print axioms exact_layer_not_high
#print axioms exact_layer_unique
#print axioms distinct_prime_power
#print axioms processed_layer_mem
#print axioms processed_layer_order_step
end Erdos287
