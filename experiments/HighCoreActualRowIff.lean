import HighRowReducedDigitIff
import HighCoreRowIff
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1200000

/-- Actual arithmetic and geometry split into a shared core
assignment plus independently truncated row congruences. -/
theorem high_core_actual_row_iff (P C:Finset ℕ) (h t:ℕ→ℕ) (a M K:ℕ)
    (ha:0<a) (hM:K*K<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤t p ∧ t p≤Nat.log p M+1 ∧ M≤K*p^h p)
    (hC:C⊆highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p))
    (hendpoint:∀ n∈highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p),n=a ∨ n=M→n∈C)
    (hcontact:∀ n∈highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p),
      n+1∈highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p)→n∈C ∧ n+1∈C)
    (hwide:∀ p∈P,∀ j,h p≤j→j<t p→a+p^j*(2*(p+(C∩highRow (Finset.Icc a M) (fun p=>p^h p) p).card)+1)<M) :
    let I:=Finset.Icc a M
    let Q:=fun p=>p^h p
    let H:=highCarrierSupport I P Q
    (∃ S⊆H,a∉H\S ∧ M∉H\S ∧ separatedHoles (H\S) ∧
      ∀ p∈P,p^(Nat.log p M+1-h p)∣∑ n∈S,Nat.lcmUpto M/n) ↔
    (∃ U⊆C,(a∈H→a∈U) ∧ (M∈H→M∈U) ∧
      (∀ n∈C,n+1∈C→n∈U ∨ n+1∈U) ∧
      ∀ p∈P,∃ T⊆(highRow I Q p).filter (fun n=>p^t p∣n)\C,
        p^(Nat.log p M+1-t p)∣∑ n∈(U∩highRow I Q p)∪T,Nat.lcmUpto M/n) := by
  classical
  dsimp only
  let I:=Finset.Icc a M
  let Q:=fun p=>p^h p
  let H:=highCarrierSupport I P Q
  let m:=fun p=>p^(Nat.log p M+1-h p)
  let w:=fun n=>Nat.lcmUpto M/n
  have hI:∀ n∈I,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩
  have hdis:=high_prime_rows_disjoint I P h M K hI
    (fun p hp=>⟨(hP p hp).1,(hP p hp).2.2.2.2⟩) hM
  have hzero:∀ p∈P,∀ n∈I,n∉highRow I Q p→m p∣w n:=by
    intro p hp n hn hnr
    have hnd:¬p^h p∣n:=fun hd=>hnr (Finset.mem_filter.mpr ⟨hn,hd⟩)
    by_cases he:h p=Nat.log p M+1
    · simp [m,he]
    · have hle:h p≤Nat.log p M:=by have hh:=hP p hp;omega
      change p^(Nat.log p M+1-h p)∣Nat.lcmUpto M/n
      rw [show Nat.log p M+1-h p=Nat.log p M-h p+1 by omega]
      exact off_high_row_weight_dvd M p (h p) n (hP p hp).1 (hP p hp).2.1 hle (hI n hn) hnd
  have hiff:=high_core_row_iff I P C Q m w a M hdis hzero hC hendpoint hcontact
  dsimp only at hiff
  rw [hiff]
  constructor
  · rintro ⟨U,hU,haU,hMU,hcover,hrow⟩
    refine ⟨U,hU,haU,hMU,hcover,?_⟩
    intro p hp
    let R:=highRow I Q p
    let Cp:=C∩R
    let Up:=U∩R
    have hUC:Up⊆Cp:=Finset.inter_subset_inter hU (by rfl)
    have hCp:Cp⊆highRow I (fun _=>p^h p) p:=Finset.inter_subset_right
    have hR:highRow I (fun _=>p^h p) p=R:=rfl
    have hdiff:R\Cp=R\C:=by ext n;simp [Cp] <;> tauto
    have hfilter: (Cp∪R.filter (fun n=>p^t p∣n))\Cp=(R.filter (fun n=>p^t p∣n))\C:=by ext n;simp [Cp] <;> tauto
    have htw:=high_row_reduced_digit_iff I Cp Up M a p (h p) (t p)
      (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 (hP p hp).2.2.2.1 ha rfl hUC hCp (hwide p hp)
    dsimp only at htw
    rw [hR,hdiff,hfilter] at htw
    exact htw.mp (hrow p hp)
  · rintro ⟨U,hU,haU,hMU,hcover,hrow⟩
    refine ⟨U,hU,haU,hMU,hcover,?_⟩
    intro p hp
    let R:=highRow I Q p
    let Cp:=C∩R
    let Up:=U∩R
    have hUC:Up⊆Cp:=Finset.inter_subset_inter hU (by rfl)
    have hCp:Cp⊆highRow I (fun _=>p^h p) p:=Finset.inter_subset_right
    have hR:highRow I (fun _=>p^h p) p=R:=rfl
    have hdiff:R\Cp=R\C:=by ext n;simp [Cp] <;> tauto
    have hfilter:(Cp∪R.filter (fun n=>p^t p∣n))\Cp=(R.filter (fun n=>p^t p∣n))\C:=by ext n;simp [Cp] <;> tauto
    have htw:=high_row_reduced_digit_iff I Cp Up M a p (h p) (t p)
      (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 (hP p hp).2.2.2.1 ha rfl hUC hCp (hwide p hp)
    dsimp only at htw
    rw [hR,hdiff,hfilter] at htw
    exact htw.mpr (hrow p hp)
#print axioms high_core_actual_row_iff
end Erdos287
