import FullPrecisionSeparatedTop
open scoped BigOperators
namespace Erdos287

/-- Over all scales M≤X, any exceptional endpoint supported by
a sufficiently high watched power lies in the same finite
product pool. Count the pool without enumerating its integers. -/
def highPowerProductPool (P:Finset ℕ) (B L:ℕ):Finset ℕ:=
  P.biUnion (fun p=>(Finset.Icc 1 L).biUnion (fun e=>(Finset.Icc 1 B).image (fun u=>u*p^e)))

theorem high_power_product_pool_card (P:Finset ℕ) (B L:ℕ) :
    (highPowerProductPool P B L).card≤P.card*L*B := by
  classical
  unfold highPowerProductPool
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑ p∈P,L*B:=by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.card_biUnion_le.trans
      calc
        _≤∑ e∈Finset.Icc 1 L,B:=by
          apply Finset.sum_le_sum
          intro e he
          exact Finset.card_image_le.trans (by simp)
        _=_:=by simp
    _=_:=by simp [Nat.mul_assoc]

theorem high_top_endpoint_in_pool (P:Finset ℕ) (t:ℕ→ℕ) (n M B L:ℕ)
    (hn:0<n ∧ n≤M) (hP:∀ p∈P,p.Prime ∧ 1≤t p ∧ t p≤L ∧ M≤B*p^t p)
    (hT:n∈highCarrierSupport (Finset.Icc 1 M) P (fun p=>p^t p)) :
    n∈highPowerProductPool P B L := by
  classical
  obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hT
  obtain ⟨hnI,hd⟩:=Finset.mem_filter.mp hnp
  obtain ⟨hpp,ht0,htL,hM⟩:=hP p hp
  obtain ⟨u,hu⟩:=hd
  have hu0:0<u:=by
    by_contra! h
    have hu':u=0:=by omega
    rw [hu',mul_zero] at hu
    omega
  have hub:u≤B:=by
    have hh:p^t p*u≤B*p^t p:=by rw [←hu];exact hn.2.trans hM
    exact Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_comm B] at hh) (pow_pos hpp.pos _)
  exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨t p,Finset.mem_Icc.mpr ⟨ht0,htL⟩,Finset.mem_image.mpr ⟨u,Finset.mem_Icc.mpr ⟨hu0,hub⟩,by rw [hu,mul_comm]⟩⟩⟩
#print axioms high_power_product_pool_card
#print axioms high_top_endpoint_in_pool
end Erdos287
