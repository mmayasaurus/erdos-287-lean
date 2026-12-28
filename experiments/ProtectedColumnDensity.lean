import ContactProtectedSmoothSupply
open scoped BigOperators
open Filter
open scoped Topology
namespace Erdos287

/-- Many columns each preserve most of the SAME candidate pool.
Double-counting gives one multiplier with many usable columns.
The argument does not require their loss sets to be independent. -/
theorem common_multiplier_column_density (E L:Finset ℕ)
    (good:ℕ→ℕ→Prop) [DecidableRel good] (ρ:ℚ)
    (hE:E.Nonempty) (_hL:L.Nonempty)
    (hcol:∀ l∈L,ρ*(E.card:ℚ)≤((E.filter (fun s=>good s l)).card:ℚ)):
    ∃ s∈E,ρ*(L.card:ℚ)≤((L.filter (good s)).card:ℚ):=by
  classical
  have he:∑ s∈E,((L.filter (good s)).card:ℚ)=
      ∑ l∈L,((E.filter (fun s=>good s l)).card:ℚ):=by
    calc
      _=∑ s∈E,∑ l∈L,if good s l then (1:ℚ) else 0:=by
        apply Finset.sum_congr rfl
        intro s hs
        rw [←Finset.sum_filter]
        simp
      _=∑ l∈L,∑ s∈E,if good s l then (1:ℚ) else 0:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro l hl
        rw [←Finset.sum_filter]
        simp
  by_contra! hno
  have hlt:∑ s∈E,((L.filter (good s)).card:ℚ)<∑ s∈E,ρ*(L.card:ℚ):=
    Finset.sum_lt_sum_of_nonempty hE hno
  have hge:∑ l∈L,ρ*(E.card:ℚ)≤∑ l∈L,((E.filter (fun s=>good s l)).card:ℚ):=Finset.sum_le_sum hcol
  simp at hlt hge
  rw [he] at hlt
  nlinarith

/-- Uniform bad-column budgets relative to the interval and a density
certificate for the common smooth pool retain at least half the
columns at one multiplier. -/
theorem common_multiplier_joint_contact (U V D:ℕ) (ρ:ℚ)
    (hUV:U<V) (hρ:0<ρ) (hD:0<D) (hmargin:8≤ρ*D)
    (E L:Finset ℕ) (P O:ℕ→Finset ℕ)
    (hL:L.Nonempty)
    (hden:ρ*((V-U:ℕ):ℚ)≤(E.card:ℚ))
    (hP:∀ l∈L,D*(P l).card≤V-U+1)
    (hO:∀ l∈L,D*(O l).card≤V-U+1):
    ∃ s∈E, (L.card:ℚ)/2≤((L.filter (fun l=>s∉P l∪O l)).card:ℚ):=by
  classical
  have hE:E.Nonempty:=by
    apply Finset.card_pos.mp
    have hh:0<(E.card:ℚ):=(mul_pos hρ (by exact_mod_cast (show 0<V-U by omega))).trans_le hden
    exact_mod_cast hh
  have hcol:∀ l∈L,(1:ℚ)/2*(E.card:ℚ)≤((E.filter (fun s=>s∉P l∪O l)).card:ℚ):=by
    intro l hl
    have hI: D*(E∩(P l∪O l)).card≤4*(V-U):=by
      have h:=Finset.card_le_card (show E∩(P l∪O l)⊆P l∪O l from Finset.inter_subset_right)
      have h2:=Finset.card_union_le (P l) (O l)
      have h3:=Nat.mul_le_mul_left D (h.trans h2)
      rw [mul_add] at h3
      have hp:=hP l hl
      have ho:=hO l hl
      omega
    have hIR:(D:ℚ)*((E∩(P l∪O l)).card:ℚ)≤4*((V-U:ℕ):ℚ):=by exact_mod_cast hI
    have hd0:0<(D:ℚ):=by exact_mod_cast hD
    have hDens:=mul_le_mul_of_nonneg_left hden hd0.le
    have hmarginR:=mul_le_mul_of_nonneg_right hmargin (show (0:ℚ)≤((V-U:ℕ):ℚ) by positivity)
    have hh:((E∩(P l∪O l)).card:ℚ)≤(E.card:ℚ)/2:=by
      apply (mul_le_mul_iff_right₀ hd0).mp
      nlinarith [show (8:ℚ)*((V-U:ℕ):ℚ)≤(D:ℚ)*E.card by nlinarith]
    have he:E.filter (fun s=>s∉P l∪O l)=E \ (P l∪O l):=by ext s; simp
    rw [he]
    have hcardR:((E \ (P l∪O l)).card:ℚ)+((E∩(P l∪O l)).card:ℚ)=(E.card:ℚ):=by exact_mod_cast Finset.card_sdiff_add_card_inter E (P l∪O l)
    linarith
  obtain ⟨s,hs,hgood⟩:=common_multiplier_column_density E L (fun s l=>s∉P l∪O l) (1/2) hE hL hcol
  exact ⟨s,hs,by linarith⟩

#print axioms common_multiplier_column_density
#print axioms common_multiplier_joint_contact
end Erdos287

namespace Erdos287
/-- Use one shared smooth pool for every small-prime column. At least
half the columns survive at some multiplier, not merely separate
smooth multipliers in separate columns. -/
theorem eventual_common_protected_multiplier
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p e U V K W:ℕ→ℕ), Tendsto M atTop atTop → Tendsto V atTop atTop →
    (∀ n,(p n).Prime ∧ p n≠2 ∧ 0<e n) →
    (∀ n,0<W n) →
    (∀ n,M n≤Cphys*(p n^e n*W n)*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
      ∀ (J:Finset ℕ) (ε:ℕ),J.Nonempty→ε<2→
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
  obtain ⟨hp',hp2,he⟩:=hp n
  refine ⟨Y,hY,?_⟩
  intro J ε hJ hε hJp
  let E:=(@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime (p n)∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc (U n) (V n))))
  let P:ℕ→Finset ℕ:=fun q=>properNeighborBad (p n^e n*q) (U n) (V n) (M n) (K n)
  let O:ℕ→Finset ℕ:=fun q=>ordinaryNeighborBad (p n^e n*q) (U n) (V n) (K n)
  have hden:ρ*((V n-U n:ℕ):ℚ)≤E.card:=hcount (U n) ε (p n) hU hUV'.le hwidth hp' hp2 hε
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

#print axioms eventual_common_protected_multiplier
end Erdos287
