import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000
/-- Greedy allocation in nondecreasing rank order. The local
allocator sees only resources of earlier ranks. -/
theorem ascending_menu_allocation {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (rank:ι→ℕ) (C:ℕ) (P:ι→Finset α→Prop)
    (hmenu:∀ i∈I,∀ J⊆I, i∉J→(∀ j∈J,rank j≤rank i)→
      ∀ T:ι→Finset α,(∀ j∈J,P j (T j)∧(T j).card≤C)→
      ∃ U:Finset α,U.card≤C∧Disjoint (J.biUnion T) U∧P i U):
    ∃ T:ι→Finset α,(∀ i∈I,P i (T i)∧(T i).card≤C)∧
      (↑I:Set ι).PairwiseDisjoint T := by
  classical
  have aux:∀ n:ℕ,∀ J⊆I,J.card=n→∃ T:ι→Finset α,
      (∀ i∈J,P i (T i)∧(T i).card≤C)∧(↑J:Set ι).PairwiseDisjoint T:=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro J hJ hcard
      by_cases hz:J.Nonempty
      · let m:=(J.image rank).max' (hz.image rank)
        obtain ⟨i,hi,him⟩:=Finset.mem_image.mp (Finset.max'_mem (J.image rank) (hz.image rank))
        have hmax:∀ j∈J,rank j≤rank i:=by
          intro j hj
          rw [him]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem rank hj)
        let K:=J.erase i
        have hK:K⊆I:=(Finset.erase_subset _ _).trans hJ
        have hlt:K.card<n:=by
          rw [←hcard]
          exact Finset.card_erase_lt_of_mem hi
        obtain ⟨T,hT,hdis⟩:=ih K.card hlt K hK rfl
        obtain ⟨U,hU,hSU,hPi⟩:=hmenu i (hJ hi) K hK (Finset.notMem_erase _ _)
          (fun j hj=>hmax j (Finset.mem_of_mem_erase hj)) T hT
        let F:=fun j=>if j=i then U else T j
        have hJK:insert i K=J:=Finset.insert_erase hi
        refine ⟨F,?_,?_⟩
        · rw [←hJK]
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|hj
          · simp [F,hPi,hU]
          · have hne:j≠i:=(Finset.mem_erase.mp hj).1
            simpa [F,hne] using hT j hj
        · rw [←hJK]
          intro x hx y hy hxy
          change Disjoint (F x) (F y)
          change x∈insert i K at hx
          change y∈insert i K at hy
          rcases Finset.mem_insert.mp hx with rfl|hxJ
          · have hy':y∈K:=(Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy)
            have hsubT:T y⊆K.biUnion T:=by intro z hz;exact Finset.mem_biUnion.mpr ⟨y,hy',hz⟩
            simpa [F,Ne.symm hxy] using hSU.symm.mono_right hsubT
          · rcases Finset.mem_insert.mp hy with rfl|hyJ
            · have hsubT:T x⊆K.biUnion T:=by intro z hz;exact Finset.mem_biUnion.mpr ⟨x,hxJ,hz⟩
              simpa [F,hxy] using hSU.mono_left hsubT
            · have hx':x≠i:=(Finset.mem_erase.mp hxJ).1
              have hy':y≠i:=(Finset.mem_erase.mp hyJ).1
              simpa [F,hx',hy'] using hdis hxJ hyJ hxy
      · have hempty:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hz
        subst J
        exact ⟨fun _=>∅,by simp,by simp⟩
  exact aux I.card I (Finset.Subset.refl _) rfl

/-- Distinct prime-power rows have distinct ranks, including powers
of the same prime. -/
theorem prime_power_rank_injective (I:Finset (ℕ×ℕ))
    (hI:∀ v∈I,v.1.Prime∧0<v.2):
    Set.InjOn (fun v:ℕ×ℕ=>v.1^v.2) (↑I:Set (ℕ×ℕ)) := by
  rintro ⟨p,j⟩ hp ⟨q,k⟩ hq he
  obtain ⟨hp',hj⟩:=hI _ hp
  obtain ⟨hq',hk⟩:=hI _ hq
  have he':p^j=q^k:=he
  have hP:p∣q^k:=he' ▸ dvd_pow_self p hj.ne'
  have hpq:p=q:=(Nat.prime_dvd_prime_iff_eq hp' hq').mp (hp'.dvd_of_dvd_pow hP)
  subst q
  have hjk:j=k:= (Nat.pow_right_injective hp'.one_lt) he'
  subst k
  rfl

theorem prime_power_rank_card (I:Finset (ℕ×ℕ)) (Q:ℕ)
    (hI:∀ v∈I,v.1.Prime∧0<v.2∧v.1^v.2≤Q): I.card≤Q := by
  classical
  have hinj:=prime_power_rank_injective I (fun v hv=>⟨(hI v hv).1,(hI v hv).2.1⟩)
  have hsub:I.image (fun v:ℕ×ℕ=>v.1^v.2)⊆Finset.Icc 1 Q:=by
    intro n hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨pow_pos (hI v hv).1.pos _,(hI v hv).2.2⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])

#print axioms ascending_menu_allocation
#print axioms prime_power_rank_injective
#print axioms prime_power_rank_card
end Erdos287
