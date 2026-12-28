import GeneralLayerBuffer
import JointContactPolylogScale
open Filter
open scoped Topology
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- A single fixed smoothness depth and density survive the combined
contact losses, provided the previously verified scale conditions
are satisfied. This theorem deliberately exposes the required geometry. -/
theorem eventual_smooth_contact_supply
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M A U V K:ℕ→ℕ), Tendsto M atTop atTop → Tendsto V atTop atTop →
    (∀ n,0<A n) →
    (∀ n,M n≤Cphys*A n*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
    ∀ ε p q e:ℕ,∀ P O:Finset ℕ,p.Prime→p≠2→q.Prime→ε<2→
      P.card≤(2*K n*(Nat.log 2 (M n)))*
        ((M n).sqrt/A n+1)*(2*(Nat.log 2 (M n))*(Nat.log 2 (M n))) →
      (∀ s∈O,U n≤s∧s≤V n∧∃ m r:ℕ,∃ σ:ℤ,1≤m∧m≤K n∧r.Prime∧
         (σ=1∨σ= -1)∧((p^e*q:ℕ):ℤ)*s+σ=m*r)→
      (ρ/2)*((V n-U n:ℕ):ℚ)≤
      (((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc (U n) (V n)))) \ (P∪O)).card:ℚ) := by
  classical
  obtain ⟨ρ,hρ,hsupply⟩:=eventual_general_root_buffer_supply R C hR hC
  obtain ⟨D,hD⟩:=exists_nat_gt ((8:ℚ)/ρ)
  have hD0:0<D:=by
    have h:0<(D:ℚ):=(div_pos (by norm_num) hρ).trans hD
    exact_mod_cast h
  have hmargin:8≤ρ*D:=by
    have hh:8<(D:ℚ)*ρ:=(div_lt_iff₀ hρ).mp hD
    linarith
  refine ⟨ρ,hρ,D,hD0,?_⟩
  intro M A U V K hM hV hA hscale hK hT hUV
  let T:ℕ→ℕ:=fun n=>V n-U n+1
  have hjoint:=eventual_joint_contact_fraction M A T K L a D Cphys hphys hM hA hscale hK hT
  filter_upwards [hjoint,hV.eventually hsupply,hUV] with n hnJ hnS hnUV
  obtain ⟨Y,hY,hYcount⟩:=hnS
  obtain ⟨hU,hUV',hW⟩:=hnUV
  refine ⟨Y,hY,?_⟩
  intro ε p q e P O hp hp2 hq hε hP hO
  have hden:=hYcount (U n) ε p hU hUV'.le hW hp hp2 hε
  have hpbound:D*P.card≤V n-U n+1:=by
    apply (Nat.mul_le_mul_left D hP).trans
    simpa [T,mul_assoc,mul_comm,mul_left_comm] using hnJ.1
  have hobound:D*O.card≤V n-U n+1:=hnJ.2 p q e (U n) (V n) O hp hq hUV'.le rfl hO
  exact joint_contact_density_in_interval (U n) (V n) D ρ hUV'.le (by omega) hρ hD0 hmargin _ P O hden hpbound hobound

#print axioms eventual_smooth_contact_supply
end Erdos287

namespace Erdos287
noncomputable def ordinaryNeighborBad (A U V K:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc U V).filter (fun s:ℕ=>∃ m P:ℕ,∃ σ:ℤ,1≤m∧m≤K∧P.Prime∧
      (σ=1∨σ= -1)∧(A:ℤ)*s+σ=m*P)

noncomputable def properNeighborBad (A U V M K:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc U V).filter (fun s:ℕ=>∃ m j r:ℕ,∃ sg:Bool,
      1≤m∧m≤K∧2≤j∧2≤r∧r^j≤M∧(A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j)

theorem mem_ordinaryNeighborBad (A U V K s:ℕ):
    s∈ordinaryNeighborBad A U V K ↔ U≤s∧s≤V∧∃ m P:ℕ,∃ σ:ℤ,1≤m∧m≤K∧P.Prime∧
      (σ=1∨σ= -1)∧(A:ℤ)*s+σ=m*P:=by
  classical
  simp [ordinaryNeighborBad,and_assoc]

theorem mem_properNeighborBad (A U V M K s:ℕ):
    s∈properNeighborBad A U V M K ↔ U≤s∧s≤V∧∃ m j r:ℕ,∃ sg:Bool,
      1≤m∧m≤K∧2≤j∧2≤r∧r^j≤M∧(A:ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j:=by
  classical
  simp [properNeighborBad,and_assoc]

theorem properNeighborBad_card (p q e U V M K:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hq2:q≠2) (hne:p≠q) (he:0<e):
    (properNeighborBad (p^e*q) U V M K).card≤
      (2*K*(Nat.log 2 M))*((M.sqrt/(p^e*q)+1)*(2*(Nat.log 2 M)*(Nat.log 2 M))) := by
  let :NeZero (p^e):=⟨pow_ne_zero _ hp.ne_zero⟩
  let :NeZero q:=⟨hq.ne_zero⟩
  let :NeZero (p^e*q):=⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  apply all_proper_power_contacts_below p q e M K hp hq hq2 hne he (Finset.Icc U V)
  · intro s hs
    obtain ⟨hU,hV,_⟩:=(mem_properNeighborBad _ _ _ _ _ _).mp hs
    exact Finset.mem_Icc.mpr ⟨hU,hV⟩
  · intro s hs
    exact ((mem_properNeighborBad _ _ _ _ _ _).mp hs).2.2

/-- All actual prime-power neighbor obstructions are removed by
the two bad sets: the exponent-one case and the proper-power case. -/
theorem no_large_prime_power_neighbor (A U V M K s:ℕ)
    (hU:U≤s) (hV:s≤V)
    (hO:s∉ordinaryNeighborBad A U V K)
    (hP:s∉properNeighborBad A U V M K):
    ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<j → r.Prime → r^j≤M → (σ=1∨σ= -1) →
       (A:ℤ)*s+σ ≠ m*(r:ℤ)^j := by
  intro m j r σ hm hmK hj hr hM hσ hEq
  by_cases hj1:j=1
  · subst j
    apply hO
    exact (mem_ordinaryNeighborBad _ _ _ _ _).mpr ⟨hU,hV,m,r,σ,hm,hmK,hr,hσ,by simpa using hEq⟩
  · apply hP
    apply (mem_properNeighborBad _ _ _ _ _ _).mpr
    rcases hσ with rfl|rfl
    · exact ⟨hU,hV,m,j,r,true,hm,hmK,by omega,hr.two_le,hM,by simpa using hEq⟩
    · exact ⟨hU,hV,m,j,r,false,hm,hmK,by omega,hr.two_le,hM,by simpa using hEq⟩

#print axioms properNeighborBad_card
#print axioms no_large_prime_power_neighbor
end Erdos287

namespace Erdos287
/-- Revisit the stalled Croot repair supply: combine the actual
bad sets, rather than assume the candidates survive them. -/
theorem eventual_actual_protected_smooth_supply
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p q e U V K:ℕ→ℕ), Tendsto M atTop atTop → Tendsto V atTop atTop →
    (∀ n,(p n).Prime ∧ p n≠2 ∧ (q n).Prime ∧ q n≠2 ∧ p n≠q n ∧ 0<e n) →
    (∀ n,M n≤Cphys*(p n^e n*q n)*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
    ∀ ε:ℕ, ε<2→∃ E:Finset ℕ,
      (ρ/2)*((V n-U n:ℕ):ℚ)≤(E.card:ℚ) ∧
      ∀ s∈E,U n≤s ∧ s≤V n ∧ s%2=ε ∧ s.Coprime (p n) ∧ boundedPrimePowers s Y ∧
      ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K n → 0<j → r.Prime → r^j≤M n → (σ=1∨σ= -1) →
       ((p n^e n*q n:ℕ):ℤ)*s+σ ≠ m*(r:ℤ)^j := by
  classical
  obtain ⟨ρ,hρ,D,hD,h⟩:=eventual_smooth_contact_supply R L a C Cphys hR hC hphys
  refine ⟨ρ,hρ,D,hD,?_⟩
  intro M p q e U V K hM hV hpr hscale hK hT hUV
  let A:ℕ→ℕ:=fun n=>p n^e n*q n
  have hA:∀ n,0<A n:=fun n=>mul_pos (pow_pos (hpr n).1.pos _) (hpr n).2.2.1.pos
  have hh:=h M A U V K hM hV hA hscale hK hT hUV
  filter_upwards [hh,hUV] with n hn hnUV
  obtain ⟨Y,hY,hcounts⟩:=hn
  obtain ⟨hp,hp2,hq,hq2,hne,he⟩:=hpr n
  let P:=properNeighborBad (A n) (U n) (V n) (M n) (K n)
  let O:=ordinaryNeighborBad (A n) (U n) (V n) (K n)
  have hpB:=properNeighborBad_card (p n) (q n) (e n) (U n) (V n) (M n) (K n) hp hq hq2 hne he
  have hpB':P.card≤(2*K n*(Nat.log 2 (M n)))*
        ((M n).sqrt/A n+1)*(2*(Nat.log 2 (M n))*(Nat.log 2 (M n))):=by
    simpa [P,A,mul_assoc] using hpB
  have hoB:∀ s∈O,U n≤s∧s≤V n∧∃ m r:ℕ,∃ σ:ℤ,1≤m∧m≤K n∧r.Prime∧
         (σ=1∨σ= -1)∧((p n^e n*q n:ℕ):ℤ)*s+σ=m*r:=fun s hs=>(mem_ordinaryNeighborBad _ _ _ _ _).mp hs
  refine ⟨Y,hY,?_⟩
  intro ε hε
  let F:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime (p n)∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc (U n) (V n))))
  refine ⟨F \ (P∪O),hcounts ε (p n) (q n) (e n) P O hp hp2 hq hε hpB' hoB,?_⟩
  intro s hs
  obtain ⟨hsF,hsBad⟩:=Finset.mem_sdiff.mp hs
  obtain ⟨hsI,hpow⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hsF
  obtain ⟨hsI,hpar,hcop,_⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hsI
  obtain ⟨hsU,hsV⟩:=Finset.mem_Icc.mp hsI
  have hsP:s∉P:=fun h=>hsBad (Finset.mem_union_left _ h)
  have hsO:s∉O:=fun h=>hsBad (Finset.mem_union_right _ h)
  exact ⟨hsU,hsV,hpar,hcop,hpow,no_large_prime_power_neighbor (A n) (U n) (V n) (M n) (K n) s hsU hsV hsO hsP⟩

#print axioms eventual_actual_protected_smooth_supply
end Erdos287

namespace Erdos287
/-- A sufficiently high maximal prime power in either neighbor
would give a forbidden small-cofactor contact. This is the physical
interpretation of the verified protected supply. -/
theorem protected_neighbor_prime_power_height (A s M K:ℕ)
    (_hA:0<A) (_hs:0<s)
    (hSafe:∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<j → r.Prime → r^j≤M → (σ=1∨σ= -1) →
       (A:ℤ)*s+σ ≠ m*(r:ℤ)^j)
    (r j x:ℕ) (hr:r.Prime) (hj:0<j)
    (hx:0<x) (hM:x≤M)
    (hnear:x=A*s+1∨x+1=A*s) (hdiv:r^j∣x):
    K<x/r^j := by
  have hmul:=Nat.div_mul_cancel hdiv
  have hm:0<x/r^j:=Nat.div_pos (Nat.le_of_dvd hx hdiv) (pow_pos hr.pos _)
  have hpow: r^j≤M:=(Nat.le_of_dvd hx hdiv).trans hM
  by_contra! hK
  rcases hnear with hh|hh
  · apply hSafe (x/r^j) j r 1 hm hK hj hr hpow (Or.inl rfl)
    have he:(x:ℤ)=(A:ℤ)*s+1:=by exact_mod_cast hh
    have he2:((x/r^j:ℕ):ℤ)*(r:ℤ)^j=x:=by exact_mod_cast hmul
    rw [←he,he2]
  · apply hSafe (x/r^j) j r (-1) hm hK hj hr hpow (Or.inr rfl)
    have he:(x:ℤ)+1=(A:ℤ)*s:=by exact_mod_cast hh
    have he2:((x/r^j:ℕ):ℤ)*(r:ℤ)^j=x:=by exact_mod_cast hmul
    rw [he2]
    linarith

#print axioms protected_neighbor_prime_power_height
end Erdos287
