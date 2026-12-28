import ProtectedColumnDensity
open scoped BigOperators Topology
open Filter
namespace Erdos287
/-- Use one shared smooth pool for every small-prime column. At least
half the columns survive at some multiplier, not merely separate
smooth multipliers in separate columns. -/
theorem eventual_common_protected_multiplier_all
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p e U V K W:ℕ→ℕ), Tendsto M atTop atTop → Tendsto V atTop atTop →
    (∀ n,(p n).Prime ∧ 0<e n) →
    (∀ n,0<W n) →
    (∀ n,M n≤Cphys*(p n^e n*W n)*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
      ∀ (J:Finset ℕ) (ε:ℕ),J.Nonempty→ε<2→(p n=2→ε=1)→
      (∀ q∈J,q.Prime∧q≠2∧q≠p n∧W n≤q)→
      ∃ s:ℕ,U n≤s∧s≤V n∧s%2=ε∧s.Coprime (p n)∧boundedPrimePowers s Y∧
       (J.card:ℚ)/2≤((@Finset.filter ℕ (fun q=>s∉properNeighborBad (p n^e n*q) (U n) (V n) (M n) (K n)∪
            ordinaryNeighborBad (p n^e n*q) (U n) (V n) (K n)) (Classical.decPred _) J).card:ℚ) := by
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
  intro M p e U V K W hM hV hp hW hscale hK hT hUV
  let A:ℕ→ℕ:=fun n=>p n^e n*W n
  let T:ℕ→ℕ:=fun n=>V n-U n+1
  have hA:∀ n,0<A n:=fun n=>mul_pos (pow_pos (hp n).1.pos _) (hW n)
  have hjoint:=eventual_joint_contact_fraction M A T K L a D Cphys hphys hM hA hscale hK hT
  filter_upwards [hjoint,hV.eventually hsupply,hUV] with n hnJ hnS hnUV
  obtain ⟨Y,hY,hcount⟩:=hnS
  obtain ⟨hU,hUV',hwidth⟩:=hnUV
  obtain ⟨hp',he⟩:=hp n
  refine ⟨Y,hY,?_⟩
  intro J ε hJ hε hodd hJp
  let E:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime (p n)∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc (U n) (V n))))
  let P:ℕ→Finset ℕ:=fun q=>properNeighborBad (p n^e n*q) (U n) (V n) (M n) (K n)
  let O:ℕ→Finset ℕ:=fun q=>ordinaryNeighborBad (p n^e n*q) (U n) (V n) (K n)
  have hden:ρ*((V n-U n:ℕ):ℚ)≤E.card:=by
    by_cases hp2:p n=2
    · have hε1:=hodd hp2
      have hd:=hcount (U n) ε 3 hU hUV'.le hwidth (by decide) (by decide) hε
      apply hd.trans
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro s hs
      obtain ⟨hsI,hpow⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
      obtain ⟨hsI,hpar,hcop,hsm⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hsI
      have hcop2:s.Coprime (p n):=by
        rw [hp2]
        apply Nat.Coprime.symm
        apply (Nat.prime_two.coprime_iff_not_dvd).2
        intro h
        have hh:=Nat.mod_eq_zero_of_dvd h
        omega
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsI,hpar,hcop2,hsm⟩,hpow⟩
    · exact hcount (U n) ε (p n) hU hUV'.le hwidth hp' hp2 hε
  have hpB:∀ q∈J,D*(P q).card≤V n-U n+1:=by
    intro q hq
    obtain ⟨hq',hq2,hne,hqW⟩:=hJp q hq
    have hh:=properNeighborBad_card (p n) q (e n) (U n) (V n) (M n) (K n) hp' hq' hq2 (Ne.symm hne) he
    have hdiv:(M n).sqrt/(p n^e n*q)≤(M n).sqrt/A n:=by
      apply Nat.div_le_div_left (Nat.mul_le_mul_left _ hqW) (hA n)
    have hbudget:(P q).card≤(2*K n*Nat.log 2 (M n))*((M n).sqrt/A n+1)*(2*Nat.log 2 (M n)*Nat.log 2 (M n)):=by
      apply hh.trans
      simp only [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hdiv _))))
    exact (Nat.mul_le_mul_left D hbudget).trans (by simpa [T,mul_assoc,mul_comm,mul_left_comm] using hnJ.1)
  have hoB:∀ q∈J,D*(O q).card≤V n-U n+1:=by
    intro q hq
    exact hnJ.2 (p n) q (e n) (U n) (V n) (O q) hp' (hJp q hq).1 hUV'.le rfl
      (fun s hs=>(mem_ordinaryNeighborBad _ _ _ _ _).mp hs)
  obtain ⟨s,hs,hgood⟩:=common_multiplier_joint_contact (U n) (V n) D ρ hUV' hρ hD0 hmargin E J P O hJ hden hpB hoB
  obtain ⟨hsI,hpow⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
  obtain ⟨hsI,hpar,hcop,_⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hsI
  obtain ⟨hsU,hsV⟩:=Finset.mem_Icc.mp hsI
  exact ⟨s,hsU,hsV,hpar,hcop,hpow,by simpa [P,O] using hgood⟩

#print axioms eventual_common_protected_multiplier_all
end Erdos287
