import XingUpperLayerModDP
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Clear only the upper layer carriers with their small cofactor
LCM. The full universal LCM contributes a unit factor modulo p^r. -/
theorem xing_upper_layer_rescale (A:Finset ℕ) (M p r:ℕ)
    (hp:p.Prime) (hr:0<r) (hrE:r≤Nat.log p M)
    (hA:∀ n∈A,0<n∧n≤M∧p^(Nat.log p M-r+1)∣n):
    let Q:=p^(Nat.log p M-r+1)
    let H:=M/Q
    let C:=Q*Nat.lcmUpto H
    p^r∣∑ n∈A,Nat.lcmUpto M/n ↔ p^r∣∑ n∈A,C/n := by
  let Q:=p^(Nat.log p M-r+1)
  let H:=M/Q
  let C:=Q*Nat.lcmUpto H
  let D:=Nat.lcmUpto M
  have hQ:0<Q:=pow_pos hp.pos _
  have hHM:H≤M:=Nat.div_le_self _ _
  have hC:0<C:=mul_pos hQ (Nat.lcmUpto_pos _)
  have hCD:C∣D:=by
    have hQD:Q∣D:=by
      apply Finset.dvd_lcm
      refine Finset.mem_Icc.mpr ⟨hQ,?_⟩
      exact (Nat.pow_le_pow_right hp.pos (by omega : Nat.log p M-r+1≤Nat.log p M)).trans
        (Nat.pow_log_le_self p (by intro h;rw [h,Nat.log_zero_right] at hrE;omega))
    have h:Nat.lcmUpto H∣D/Q:=by
      apply Finset.lcm_dvd
      intro j hj
      have hi:=Finset.mem_Icc.mp hj
      have hprod:Q*j∣D:=by
        apply Finset.dvd_lcm
        exact Finset.mem_Icc.mpr ⟨mul_pos hQ hi.1,by
          have hh:Q*H≤M:=by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
          exact (Nat.mul_le_mul_left Q hi.2).trans hh⟩
      have hprod':Q*j∣Q*(D/Q):=by rw [Nat.mul_div_cancel' hQD];exact hprod
      exact (Nat.mul_dvd_mul_iff_left hQ).mp hprod'
    change Q*Nat.lcmUpto H∣D
    have hh:=Nat.mul_dvd_mul_left Q h
    rwa [Nat.mul_div_cancel' hQD] at hh
  let u:=D/C
  have hu:0<u:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hCD) hC
  have heu:u*C=D:=Nat.div_mul_cancel hCD
  have htop:p^Nat.log p M∣C:=by
    have hq:p^Nat.log p M=Q*p^(r-1):=by
      dsimp [Q];rw [←pow_add];congr 1;omega
    rw [hq]
    apply Nat.mul_dvd_mul_left
    apply Finset.dvd_lcm
    refine Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,?_⟩
    apply (Nat.le_div_iff_mul_le hQ).2
    rw [Nat.mul_comm,←hq]
    exact Nat.pow_log_le_self p (by
      intro h
      rw [h,Nat.log_zero_right] at hrE
      omega)
  have hnot:¬p∣u:=by
    intro hd
    have hh:p^(Nat.log p M+1)∣D:=by
      rw [←heu,pow_succ,Nat.mul_comm]
      exact Nat.mul_dvd_mul hd htop
    have hval:Nat.log p M+1≤D.factorization p:=(hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero M)).mp hh
    change Nat.log p M+1≤(Nat.lcmUpto M).factorization p at hval
    rw [Nat.factorization_lcmUpto M hp] at hval
    omega
  have hcop:(p^r).Coprime u:=(hp.coprime_iff_not_dvd.mpr hnot).pow_left _
  have hsum:∑ n∈A,D/n=u*(∑ n∈A,C/n):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨h0,hM,j,hj⟩:=hA n hn
    have hj0:0<j:=by
      by_contra! hh
      have hz:j=0:=by omega
      simp [hz] at hj
      omega
    have hjH:j≤H:=(Nat.le_div_iff_mul_le hQ).2 (by rw [Nat.mul_comm,←hj];exact hM)
    have hnC:n∣C:=by rw [hj];exact Nat.mul_dvd_mul_left _ (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj0,hjH⟩))
    have hnD:=hnC.trans hCD
    apply Nat.eq_of_mul_eq_mul_right h0
    rw [Nat.div_mul_cancel hnD,Nat.mul_assoc,Nat.div_mul_cancel hnC,heu]
  change p^r∣∑ n∈A,D/n ↔ p^r∣∑ n∈A,C/n
  rw [hsum]
  exact ⟨fun h=>hcop.dvd_of_dvd_mul_left h,fun h=>h.trans (dvd_mul_left _ _)⟩

#print axioms xing_upper_layer_rescale
end
end Erdos287
