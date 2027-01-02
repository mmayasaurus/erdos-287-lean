import CompactPengCollisionMassBound
import CompactPengMertensNormalize
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

/-- A prime decoration has one absent state and three choices per coordinate.
An absolute-weight bound does not use any cancellation of the signs. -/
def compactAbsState {k:ℕ} (p:ℕ) (v:PrimeState k):ℝ :=
  if v=0 then 1 else 1/((p:ℝ)-1)

def compactAbsDecoration {k W:ℕ} (a:PrimeDecoration k W):ℝ :=
  ∏ p∈a.support,compactAbsState (p:ℕ) (a p)

theorem compact_abs_state_nonneg {k:ℕ} (p:ℕ) (hp:p.Prime) (v:PrimeState k):
    0≤compactAbsState p v:=by
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  unfold compactAbsState
  split_ifs; norm_num; exact div_nonneg (by norm_num) (by linarith)

theorem compact_abs_decoration_nonneg {k W:ℕ} (a:PrimeDecoration k W):0≤compactAbsDecoration a:=by
  exact Finset.prod_nonneg fun p _=>compact_abs_state_nonneg _ p.property.1 _

theorem compact_abs_state_sum (k p:ℕ):
    (∑ v:PrimeState k,compactAbsState p v)=1+3*(k:ℝ)/((p:ℝ)-1):=by
  classical
  let f:PrimeState k→ℝ:=fun v=>if v=0 then 1 else 0
  have hcard:Fintype.card (PrimeState k)=1+3*k:=by
    rw [Fintype.card_congr (show PrimeState k ≃ Unit ⊕ (Fin k ⊕ (Fin k ⊕ Fin k)) from
      { toFun:=fun v=>match v with
          | .absent=>.inl ()
          | .left i=>.inr (.inl i)
          | .right i=>.inr (.inr (.inl i))
          | .both i=>.inr (.inr (.inr i))
        invFun:=fun v=>match v with
          | .inl _=>.absent
          | .inr (.inl i)=>.left i
          | .inr (.inr (.inl i))=>.right i
          | .inr (.inr (.inr i))=>.both i
        left_inv:=by intro v;cases v <;> rfl
        right_inv:=by rintro (_|_|_|_) <;> rfl })]
    simp;omega
  have he:(∑ v:PrimeState k,compactAbsState p v)=
      ∑ v:PrimeState k,((if v=0 then (1:ℝ) else 0)+(if v=0 then 0 else 1/((p:ℝ)-1))):=by
    apply Finset.sum_congr rfl
    intro v _
    unfold compactAbsState
    split_ifs <;> simp
  rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true]
  have H:(∑ v:PrimeState k,if v=0 then (0:ℝ) else 1/((p:ℝ)-1))=
    ((Fintype.card (PrimeState k)-1:ℕ):ℝ)*(1/((p:ℝ)-1)):=by
    have h:=Finset.sum_erase_add (univ:Finset (PrimeState k)) (fun v=>if v=0 then (0:ℝ) else 1/((p:ℝ)-1)) (mem_univ 0)
    simp only [ite_true,add_zero] at h
    rw [←h]
    have H2:∀ v∈(univ:Finset (PrimeState k)).erase 0,(if v=0 then (0:ℝ) else 1/((p:ℝ)-1))=1/((p:ℝ)-1):=by intro v hv;rw [if_neg (mem_erase.mp hv).1]
    rw [sum_congr rfl H2]
    simp
  rw [H,hcard]
  simp
  ring

theorem compact_abs_stateBox_sum {k W:ℕ} (P:Finset (OutsidePrime W)):
    (∑ a∈stateBox (M:=PrimeState k) P,compactAbsDecoration a)=
      ∏ p∈P,(1+3*(k:ℝ)/((p:ℝ)-1)):=by
  classical
  let w:OutsidePrime W→PrimeState k→ℂ:=fun p v=>(compactAbsState (p:ℕ) v:ℂ)
  have hw:∀ p,w p 0=1:=by intro p;simp [w,compactAbsState]
  have H:=sum_stateBox w hw P
  have he(a:PrimeDecoration k W):decorationProduct w a=(compactAbsDecoration a:ℂ):=by
    unfold decorationProduct compactAbsDecoration w
    push_cast;rfl
  simp_rw [he] at H
  have H2:∀ p:OutsidePrime W,∑ v:PrimeState k,w p v=(1+3*(k:ℝ)/((p:ℝ)-1):ℂ):=by
    intro p
    unfold w
    rw [←Complex.ofReal_sum,compact_abs_state_sum]
    push_cast;rfl
  simp_rw [H2] at H
  exact_mod_cast H


theorem compact_abs_stateBox_active_sum {k W:ℕ} (P:Finset (OutsidePrime W)) (p:OutsidePrime W)
    (hp:p∈P):
    (∑ a∈(stateBox (M:=PrimeState k) P).filter (fun a=>p∈a.support),compactAbsDecoration a)
      =(3*(k:ℝ)/((p:ℝ)-1))*∏ r∈P.erase p,(1+3*(k:ℝ)/((r:ℝ)-1)):=by
  classical
  have hsplit:(stateBox (M:=PrimeState k) P).filter (fun a=>p∉a.support)=stateBox (P.erase p):=by
    ext a
    simp only [mem_filter,mem_stateBox]
    constructor
    · intro H r hr
      exact mem_erase.mpr ⟨fun h=>H.2 (h ▸ hr),H.1 hr⟩
    · intro H
      exact ⟨fun r hr=>(mem_erase.mp (H hr)).2,fun hp'=>(mem_erase.mp (H hp')).1 rfl⟩
  have hsum:=Finset.sum_filter_add_sum_filter_not (s:=stateBox (M:=PrimeState k) P)
    (p:=fun a=>p∈a.support) (f:=compactAbsDecoration)
  change (∑ a∈(stateBox (M:=PrimeState k) P).filter (fun a=>p∈a.support),compactAbsDecoration a)+
    (∑ a∈(stateBox (M:=PrimeState k) P).filter (fun a=>p∉a.support),compactAbsDecoration a)=
    ∑ a∈stateBox (M:=PrimeState k) P,compactAbsDecoration a at hsum
  rw [hsplit,compact_abs_stateBox_sum,compact_abs_stateBox_sum] at hsum
  have heq: (∏ r∈P,(1+3*(k:ℝ)/((r:ℝ)-1)))=
    (1+3*(k:ℝ)/((p:ℝ)-1))*∏ r∈P.erase p,(1+3*(k:ℝ)/((r:ℝ)-1)):=
      (Finset.mul_prod_erase P _ hp).symm
  rw [heq] at hsum
  linarith
#print axioms compact_abs_state_sum
#print axioms compact_abs_stateBox_sum
#print axioms compact_abs_stateBox_active_sum
end
end Erdos287.CompactPole
