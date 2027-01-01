import XingEnergyLower
import SmoothProductSupply
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Prime-subset products carry exactly their chosen prime set, and every
chosen prime occurs to exponent one. -/
theorem xing_prime_subset_factorization (P:Finset ℕ)
    (hP:∀ p∈P,p.Prime) (q:ℕ) :
    (∏ p∈P,p).factorization q = if q∈P then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp=>(hP p hp).ne_zero)]
  calc
    ∑ p∈P,p.factorization q = ∑ p∈P, (if q=p then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hP p hp).factorization, Finsupp.single_apply]
    _ = _ := by simp

theorem xing_prime_subset_inj (P:Finset ℕ) (hP:∀ p∈P,p.Prime) :
    Set.InjOn (fun T:Finset ℕ=>∏ p∈T,p) (↑P.powerset : Set (Finset ℕ)) := by
  intro A hA B hB h
  have ha:=Finset.mem_powerset.mp hA
  have hb:=Finset.mem_powerset.mp hB
  ext q
  have hq:=congrArg (fun n:ℕ=>n.factorization q) h
  rw [xing_prime_subset_factorization A (fun p hp=>hP p (ha hp)),
    xing_prime_subset_factorization B (fun p hp=>hP p (hb hp))] at hq
  by_cases hqa:q∈A <;> by_cases hqb:q∈B <;> simp_all

/-- Exact count of distinct squarefree products of a variable number of odd
primes, including the range and prime exclusion conditions. -/
theorem xing_squarefree_product_band (P:Finset ℕ) (q L U r:ℕ)
    (hq:q.Prime) (hP:∀ p∈P,p.Prime∧Odd p∧p≠q∧L≤p∧p≤U) :
    ∃ S:Finset ℕ,S.card=P.card.choose r ∧
      ∀ n∈S,0<n∧Odd n∧¬q∣n ∧ L^r≤n∧n≤U^r ∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤U) := by
  classical
  let f:=fun T:Finset ℕ=>∏ p∈T,p
  let S:=(P.powersetCard r).image f
  have hinj:Set.InjOn f (↑(P.powersetCard r):Set (Finset ℕ)):=by
    apply (xing_prime_subset_inj P (fun p hp=>(hP p hp).1)).mono
    intro T hT
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
  refine ⟨S,by rw [Finset.card_image_of_injOn hinj,Finset.card_powersetCard],?_⟩
  intro n hn
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hT
  have hTprime:∀ p∈T,p.Prime:=fun p hp=>(hP p (hsub hp)).1
  have hn0:0<f T:=Finset.prod_pos fun p hp=>(hTprime p hp).pos
  have ho:Odd (f T):=by
    dsimp [f]
    have ht : ∀ p∈T,Odd p := fun p hp=>(hP p (hsub hp)).2.1
    clear * - ht
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact (ht a (Finset.mem_insert_self _ _)).mul (ih (fun p hp=>ht p (Finset.mem_insert_of_mem hp)))
  have hqfree:¬q∣f T:=by
    intro hd
    have hqpos:=hq.factorization_pos_of_dvd hn0.ne' hd
    rw [xing_prime_subset_factorization T hTprime] at hqpos
    by_cases he:q∈T
    · exact (hP q (hsub he)).2.2.1 rfl
    · simp [he] at hqpos
  have hlo:L^r≤f T:=by
    rw [←hcard,←Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.1
  have hhi:f T≤U^r:=by
    rw [←hcard,←Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.2
  refine ⟨hn0,ho,hqfree,hlo,hhi,?_⟩
  intro p hp hpd
  have hpos:=hp.factorization_pos_of_dvd hn0.ne' hpd
  rw [xing_prime_subset_factorization T hTprime] at hpos ⊢
  by_cases hh:p∈T
  · simp [hh,(hP p (hsub hh)).2.2.2.2]
  · simp [hh] at hpos

#print axioms xing_prime_subset_factorization
#print axioms xing_prime_subset_inj
#print axioms xing_squarefree_product_band
end Erdos287
