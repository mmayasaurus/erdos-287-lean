import SmoothProductSupply
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Within any interval of length four, two numbers have a prescribed
parity; they cannot both be divisible by an odd prime. Hence every
complete four-block contributes a parity-compatible p-free cofactor. -/
theorem four_block_parity_coprime (a ε p:ℕ) (hp:p.Prime) (hp2:p≠2) (hε:ε<2) :
    ∃ m:ℕ,a≤m∧m<a+4∧m%2=ε∧m.Coprime p := by
  let u:=if a%2=ε then a else a+1
  have hu:a≤u∧u<a+2∧u%2=ε:=by
    dsimp [u];split <;> omega
  by_cases hc:u.Coprime p
  · exact ⟨u,hu.1,by omega,hu.2.2,hc⟩
  · have hd:p∣u:=by
      by_contra h
      exact hc (hp.coprime_iff_not_dvd.mpr h).symm
    have hnd:¬p∣u+2:=by
      intro hh
      have h2:p∣2:=by simpa using Nat.dvd_sub hh hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    exact ⟨u+2,by omega,by omega,by omega,(hp.coprime_iff_not_dvd.mpr hnd).symm⟩

#print axioms four_block_parity_coprime
end Erdos287

namespace Erdos287
/-- Count a guaranteed quarter of a long cofactor interval with prescribed
parity and coprimality to any odd prime, uniformly in that prime. -/
theorem parity_coprime_interval_count (a b ε p:ℕ) (hp:p.Prime) (hp2:p≠2) (hε:ε<2) :
    (b-a+1)/4≤((Finset.Icc a b).filter (fun m=>m%2=ε∧m.Coprime p)).card := by
  classical
  let N:=(b-a+1)/4
  let S:=(Finset.Icc a b).filter (fun m=>m%2=ε∧m.Coprime p)
  have hw:∀ i:ℕ,∃ m:ℕ,a+4*i≤m∧m<a+4*i+4∧m%2=ε∧m.Coprime p:=fun i=>
    four_block_parity_coprime (a+4*i) ε p hp hp2 hε
  choose f hf using hw
  have hsub:(Finset.range N).image f⊆S:=by
    intro m hm
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hm
    obtain ⟨hlo,hhi,hpar,hcop⟩:=hf i
    have hiN:=Finset.mem_range.mp hi
    have hN:4*N≤b-a+1:=by dsimp [N]; simpa [mul_comm] using Nat.div_mul_le_self (b-a+1) 4
    have hab:a≤b:=by
      by_contra hn
      have : b-a=0:=by omega
      simp [N,this] at hiN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpar,hcop⟩
  have hinj:Function.Injective f:=by
    intro i j he
    obtain ⟨hi1,hi2,_⟩:=hf i
    obtain ⟨hj1,hj2,_⟩:=hf j
    omega
  change N≤S.card
  rw [←Finset.card_range N,←Finset.card_image_of_injective _ hinj]
  exact Finset.card_le_card hsub

#print axioms parity_coprime_interval_count
end Erdos287

namespace Erdos287
/-- For a dyadic current prime-power carrier p=2, odd cofactors have
coprimality automatically. Every two consecutive slots suffice. -/
theorem odd_cofactor_interval_count (a b:ℕ) :
    (b-a+1)/2≤((Finset.Icc a b).filter (fun m=>m%2=1∧m.Coprime 2)).card := by
  classical
  let N:=(b-a+1)/2
  let S:=(Finset.Icc a b).filter (fun m=>m%2=1∧m.Coprime 2)
  let f:ℕ→ℕ:=fun i=>a+2*i+(if a%2=1 then 0 else 1)
  have hf:∀ i, a+2*i≤f i∧f i<a+2*i+2∧f i%2=1:=by
    intro i
    dsimp [f]
    split <;> omega
  have hsub:(Finset.range N).image f⊆S:=by
    intro m hm
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hm
    obtain ⟨hlo,hhi,hpar⟩:=hf i
    have hiN:=Finset.mem_range.mp hi
    have hN:2*N≤b-a+1:=by dsimp [N]; simpa [mul_comm] using Nat.div_mul_le_self (b-a+1) 2
    have hab:a≤b:=by
      by_contra hn
      have : b-a=0:=by omega
      simp [N,this] at hiN
    have hcop: (f i).Coprime 2:= by
      apply (Nat.prime_two.coprime_iff_not_dvd.mpr _).symm
      intro hd
      have hzero:=Nat.mod_eq_zero_of_dvd hd
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hpar,hcop⟩
  have hinj:Function.Injective f:=by
    intro i j he
    obtain ⟨hi1,hi2,_⟩:=hf i
    obtain ⟨hj1,hj2,_⟩:=hf j
    omega
  change N≤S.card
  rw [←Finset.card_range N,←Finset.card_image_of_injective _ hinj]
  exact Finset.card_le_card hsub

#print axioms odd_cofactor_interval_count
end Erdos287

namespace Erdos287
/-- Quantitative cofactor supply in a physical interval [U,V], where
the large-prime product d is fixed. The interval width in cofactor
coordinates loses at most two from the floor/ceiling conversion. -/
theorem parity_cofactor_physical_interval (U V d ε p:ℕ)
    (hd:0<d) (hUV:U≤V) (hp:p.Prime) (hp2:p≠2) (hε:ε<2) :
    ((V-U)/d)/4 ≤
      ((Finset.Icc ((U+d-1)/d) (V/d)).filter (fun m=>m%2=ε∧m.Coprime p)).card := by
  have hh:=parity_coprime_interval_count ((U+d-1)/d) (V/d) ε p hp hp2 hε
  have hceil : (U+d-1)/d ≤ U/d+1 := by
    have hlt:(U+d-1)/d<U/d+2:=by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have hmod:U%d<d:=Nat.mod_lt _ hd
      have hEq:U=U/d*d+U%d:=by simpa [mul_comm] using (Nat.div_add_mod U d).symm
      rw [Nat.add_mul]; omega
    omega
  have hdiv:(V-U)/d+U/d≤V/d:=by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have ha:=Nat.div_mul_le_self (V-U) d
    have hb:=Nat.div_mul_le_self U d
    rw [Nat.add_mul]
    omega
  have hbound:(V-U)/d≤V/d-((U+d-1)/d)+1:=by omega
  exact (Nat.div_le_div_right hbound).trans hh

#print axioms parity_cofactor_physical_interval
end Erdos287

namespace Erdos287
/-- Product construction in a given physical interval with correct
parity and p-free cofactor count, after quotienting the multiplicities.
Only the large prime subset geometry is assumed. -/
theorem parity_smooth_product_interval_supply (U V Y L k ε p:ℕ)
    (hU:0<U) (hUV:U≤V) (hL:2≤L) (hK:V<L^(k+1))
    (hp:p.Prime) (hp2:p≠2) (hε:ε<2)
    (P:Finset (Finset ℕ))
    (hP:∀ A∈P,∀ q∈A,q.Prime∧L≤q∧q≤Y∧q≠p∧q≠2)
    (hprod:∀ A∈P,0<∏ q∈A,q)
    (hcof:∀ A∈P,V/(∏ q∈A,q)≤Y)
    (hceil:∀ A∈P,1≤(U+(∏ q∈A,q)-1)/(∏ q∈A,q))
    (hphysical:∀ A∈P,∀ m:ℕ,(U+(∏ q∈A,q)-1)/(∏ q∈A,q)≤m→m≤V/(∏ q∈A,q)→
      U≤(∏ q∈A,q)*m∧(∏ q∈A,q)*m≤V) :
    ∑ A∈P,((V-U)/(∏ q∈A,q))/4≤
      2^k*((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
        (Classical.decPred _) (Finset.Icc U V)).card) := by
  classical
  let d:Finset ℕ→ℕ:=fun A=>∏ q∈A,q
  let M:Finset ℕ→Finset ℕ:=fun A=> (Finset.Icc ((U+d A-1)/d A) (V/d A)).filter (fun m=>m%2=ε∧m.Coprime p)
  let S:=@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
        (Classical.decPred _) (Finset.Icc U V)
  have hsize: ∑ A∈P,((V-U)/d A)/4≤∑ A∈P,(M A).card:=by
    apply Finset.sum_le_sum
    intro A hA
    exact parity_cofactor_physical_interval U V (d A) ε p (hprod A hA) hUV hp hp2 hε
  refine hsize.trans (smooth_product_supply_count V Y L k hL hK P M
    (fun A hA q hq=>⟨(hP A hA q hq).1,(hP A hA q hq).2.1,(hP A hA q hq).2.2.1⟩) ?_ S ?_)
  · intro A hA m hm
    obtain ⟨hmI,hmPar,hmCop⟩:=Finset.mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩:=Finset.mem_Icc.mp hmI
    have hh:=hphysical A hA m hmlo hmhi
    exact ⟨by have hc:=hceil A hA; change 1≤(U+d A-1)/d A at hc; omega,hmhi.trans (hcof A hA),by omega,hh.2⟩
  · intro A hA m hm
    obtain ⟨hmI,hmPar,hmCop⟩:=Finset.mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩:=Finset.mem_Icc.mp hmI
    have hh:=hphysical A hA m hmlo hmhi
    have hpA:(d A).Coprime p:=by
      apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hqP,_,_,hne,_⟩:=hP A hA q hq
      exact (Nat.coprime_primes hqP hp).mpr hne
    have hodd:Odd (d A):=by
      apply Nat.not_even_iff_odd.mp
      intro he
      have htwo:2∣d A:=even_iff_two_dvd.mp he
      have hcop:(d A).Coprime 2:=by
        apply Nat.Coprime.prod_left
        intro q hq
        exact (Nat.coprime_primes (hP A hA q hq).1 Nat.prime_two).mpr (hP A hA q hq).2.2.2.2
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm) htwo
    have hpar:(d A*m)%2=ε:=by rw [Nat.mul_mod,(Nat.odd_iff.mp hodd),hmPar];omega
    apply (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    refine ⟨Finset.mem_Icc.mpr hh,hpar,hpA.mul_left hmCop,?_⟩
    exact smooth_product_from_factors A m Y (by have hc:=hceil A hA; change 1≤(U+d A-1)/d A at hc; omega) (hmhi.trans (hcof A hA))
      (fun q hq=>⟨(hP A hA q hq).1,(hP A hA q hq).2.2.1⟩)

#print axioms parity_smooth_product_interval_supply
end Erdos287

namespace Erdos287
/-- The ordinary floor/ceiling endpoints automatically imply
the physical product bounds; no extra numerical hypothesis needed. -/
theorem cofactor_ceil_floor_geometry (U V d m:ℕ) (hd:0<d)
    (hlo:(U+d-1)/d≤m) (hhi:m≤V/d) :
    U≤d*m∧d*m≤V := by
  have hu:U≤((U+d-1)/d)*d:=by
    have hmod:(U+d-1)%d<d:=Nat.mod_lt _ hd
    have he:=Nat.div_add_mod (U+d-1) d
    rw [mul_comm d] at he
    omega
  exact ⟨hu.trans (by simpa [mul_comm] using Nat.mul_le_mul_right d hlo),
    by simpa [mul_comm] using (Nat.mul_le_mul_right d hhi).trans (Nat.div_mul_le_self V d)⟩

theorem cofactor_ceil_positive (U d:ℕ) (hU:0<U) (hd:0<d) :
    1≤(U+d-1)/d := Nat.div_pos (by omega) hd

#print axioms cofactor_ceil_floor_geometry
#print axioms cofactor_ceil_positive
end Erdos287
