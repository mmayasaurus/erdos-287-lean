import CompactAllOddPrimes
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
/-- A congruence class admits k+1 distinct representatives in any
integer interval of sufficient length. -/
theorem interval_progression_supply (A B M r k:ℕ) (hM:0<M) (hr:r<M)
    (hB:A+(k+1)*M≤B):
    ∃ F:Finset ℕ,F.card=k+1 ∧ ∀ t∈F,A≤t∧t≤B∧t%M=r := by
  let a:=A+(r+M-A%M)%M
  have ha:A≤a:=by dsimp [a];omega
  have hb:a<A+M:=by dsimp [a];have :=Nat.mod_lt (r+M-A%M) hM;omega
  have hmod:a%M=r:=by
    dsimp [a]
    have hA:=Nat.mod_lt A hM
    have h1: A%M≤r+M:=by omega
    have hAeq:=Nat.mod_add_div A M
    have he:A+(r+M-A%M)=r+M*(A/M+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    rw [Nat.add_mod_mod,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  let f:ℕ→ℕ:=fun i=>a+i*M
  refine ⟨(Finset.range (k+1)).image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective f from ?_)]
    simp
    intro i j h
    dsimp [f] at h
    exact Nat.eq_of_mul_eq_mul_right hM (by omega)
  · intro t ht
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
    have hi':i≤k:=by have :=Finset.mem_range.mp hi;omega
    have hmul:=Nat.mul_le_mul_right M hi'
    refine ⟨by dsimp [f];omega,?_,?_⟩
    · dsimp [f];nlinarith
    · dsimp [f];rw [Nat.add_mul_mod_self_right,hmod]

theorem scaled_progression_avoid (F X K:Finset ℕ) (hF: X.card*K.card<F.card):
    ∃ t∈F,∀ x∈X,0<x→x*t∉K := by
  classical
  by_contra! h
  let bad:ℕ→Finset ℕ:=fun x=>F.filter (fun t=>0<x∧x*t∈K)
  have hcard:∀ x∈X,(bad x).card≤K.card:=by
    intro x hx
    by_cases hx0:0<x
    · have hinj:Set.InjOn (fun t:ℕ=>x*t) (↑(bad x):Set ℕ):=fun a ha b hb hab=>Nat.eq_of_mul_eq_mul_left hx0 hab
      rw [←Finset.card_image_of_injOn hinj]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp ht).2.2
    · simp [bad,hx0]
  have hsub:F⊆X.biUnion bad:=by
    intro t ht
    obtain ⟨x,hx,hx0,hxt⟩:=h t ht
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨ht,hx0,hxt⟩⟩
  have hh:= (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2:=Finset.sum_le_sum hcard
  simp at h2
  omega

#print axioms interval_progression_supply
#print axioms scaled_progression_avoid
end Erdos287.FreeLayerLift
