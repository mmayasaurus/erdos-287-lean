import CompactBinaryRecurrence
import CompactLowerRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open CompactWideRecurrence

theorem dyadic_logstep_aligned_endpoints (P:Finset ℕ) (hP:∀ p∈P,3≤p) (R N : ℕ) (hR:0<R) :
    ∃ B : ℕ, ∃ e : ℕ → ℕ, N < B ∧ B≤125*2^(((201*(Nat.log 2 (P.sup id)+2))^P.card*R^2)*(Nat.log 2 (N+P.sup id+100)+10)) ∧ 2 ≤ B ∧ 20∣B ∧
      (∀ p∈P,94*p^(e p+1)<100*B) ∧
      (∀ p∈P,0<e p) ∧
      (∀ p∈P,p^(e p)≤B) ∧
      (∀ p∈P,100*B<99*p^(e p+1)) ∧ (3∈P→R∣e 3+1) ∧ (5∈P→R∣e 5+1) ∧ ¬8∣B ∧ ¬8∣((B+4)/5) := by
  let ι := {p : ℕ // p ∈ P}
  let p : ι → ℕ := Subtype.val
  have hp : ∀ i, 1 < p i := fun i => by change 1 < i.val; have :=hP _ i.property;omega
  let L:=P.sup id
  have hpmax : ∀ i, p i ≤ L := by
    intro i
    exact Finset.le_sup (f:=id) i.property
  letI : Fintype ι:=FinsetCoe.fintype P
  obtain ⟨n,m,hnm,hm,hbin,hperiod3,hperiod5⟩ := binary_phase_recurrence p hp L hpmax R (Nat.log 2 (N+L+100)+9) hR
  have hc:Fintype.card ι=P.card:=by simp [ι]
  rw [hc] at hm
  rw [show Nat.log 2 (N+L+100)+9+1=Nat.log 2 (N+L+100)+10 by omega] at hm
  let d := m-n
  let B := 125*2^(d-7)-20
  let j (q : ℕ) := Nat.log q (2^m) - Nat.log q (2^n)
  let e (q : ℕ) := j q - 1
  have hd : Nat.log 2 (N+L+100)+9 < d := by dsimp [d]; omega
  have hpow : 2^d = 128*2^(d-7) := by
    conv_lhs => rw [← show 7+(d-7)=d by omega, pow_add]
    rfl
  have hlarge : N+L+100 < 2^(d-7) := by
    have h:=Nat.lt_pow_succ_log_self (by decide:1<2) (N+L+100)
    exact h.trans_le (Nat.pow_le_pow_right (by decide:0<2) (by omega))
  have hBlarge : N < B := by dsimp [B]; omega
  have hB2 : 2 ≤ B := by dsimp [B]; omega
  have bounds : ∀ q∈P, 0<e q ∧ 94*q^(e q+1)<100*B ∧ 100*B<99*q^(e q+1) := by
    intro q hq
    have hqmin := hP q hq
    have hqmax := hpmax ⟨q,hq⟩
    change q ≤ L at hqmax
    have hr := phase_ratio (show 1<q by omega) (show n≤m by omega) (hbin ⟨q,hq⟩).1 (hbin ⟨q,hq⟩).2
    change 100*q^(j q) < 101*2^d ∧ 100*2^d < 101*q^(j q) at hr
    have hj : 2 ≤ j q := by
      by_contra! h
      have hh : q^(j q) ≤ q^1 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at hh
      rw [hpow] at hr
      omega
    have he : e q+1=j q := by dsimp [e]; omega
    have hpowq : q^(j q)=q^(e q)*q := by rw [← he,pow_succ]
    refine ⟨by dsimp [e]; omega, ?_, ?_⟩
    · have hr2 := hr.1
      rw [← he,hpow] at hr2
      dsimp [B]
      omega
    · rw [he]
      have hr2 := hr.2
      rw [hpow] at hr2
      dsimp [B]
      omega
  have hB20 : 20∣B := by
    have h4:4∣2^(d-7):=by
      rw [←show 2^2=4 by decide]
      exact pow_dvd_pow _ (by omega)
    obtain ⟨k,hk⟩:=h4
    exact ⟨25*k-1,by dsimp [B];rw [hk];omega⟩
  have hbound:B≤125*2^(((201*(Nat.log 2 L+2))^P.card*R^2)*(Nat.log 2 (N+L+100)+10)):=by
    dsimp [B]
    apply (Nat.sub_le _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    dsimp [d]
    omega
  refine ⟨B,e,hBlarge,hbound,hB2,hB20,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun q hq => (bounds q hq).2.1
  · exact fun q hq => (bounds q hq).1
  · intro q hq
    have h := (bounds q hq).2.1
    have hpq:=hP q hq
    rw [pow_succ] at h
    have hm:=Nat.mul_le_mul_left (q^(e q)) hpq
    nlinarith
  · exact fun q hq => (bounds q hq).2.2
  · intro hq
    have he:e 3+1=j 3:=by have :=(bounds 3 hq).1;dsimp [e] at *;omega
    rw [he]
    exact hperiod3
  · intro hq
    have he:e 5+1=j 5:=by have :=(bounds 5 hq).1;dsimp [e] at *;omega
    rw [he]
    exact hperiod5
  · have h8:8∣2^(d-7):=by
      rw [←show 2^3=8 by decide]
      exact pow_dvd_pow _ (by omega)
    obtain ⟨k,hk⟩:=h8
    have he:B=1000*k-20:=by dsimp [B];rw [hk];omega
    constructor <;> intro h
    · obtain ⟨l,hl⟩:=h
      omega
    · obtain ⟨l,hl⟩:=h
      omega

#print axioms dyadic_logstep_aligned_endpoints
end Erdos287.FreeLayerLift
