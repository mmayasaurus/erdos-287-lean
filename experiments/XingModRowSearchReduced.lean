import XingModCapReduction
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Only one maximal exponent and one minimal complete cofactor cap
per prime are required. All other admissible witnesses are redundant. -/
theorem xing_mod_reject_reduced (P U:Finset ℕ) (Y M J:ℕ) (hPU:P⊆U):
    xingModCanReject P U Y M J ↔
    ∃ p∈Nat.primesLE M,
      let e:=Nat.log p M
      let Q:=p^e
      let H:=M/Q
      0<e∧Y<Q∧0<H∧H≤J∧H<p∧
      let I:=Finset.Icc 1 H
      let F:=I.filter fun j=>Q*j∈P
      let V:=I.filter fun j=>Q*j∈U
      let D:=Nat.lcmUpto H
      (p-(∑ j∈F,D/j)%p)%p∉xingTopModDP p (fun j=>D/j) ((V\F).sort (·≤·)) := by
  constructor
  · rintro ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,hbad⟩
    let H:=M/p^e
    let I:=Finset.Icc 1 H
    let F:=I.filter fun j=>p^e*j∈P
    let V:=I.filter fun j=>p^e*j∈U
    have hH:0<H:=Nat.div_pos hm (pow_pos hp.pos _)
    have hpM:p≤M:=by
      have h: p^1≤p^e:=Nat.pow_le_pow_right hp.pos he
      exact (by simpa using h.trans hm)
    have hmax:Nat.log p M=e:=by
      apply Nat.log_eq_of_pow_le_of_lt_pow hm
      have hh:M/p^e<p:= hj.trans_lt hjp
      rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mp hh |>.trans_le (by rw [Nat.mul_comm])
    have hf:F⊆V:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hPU (Finset.mem_filter.mp hj).2⟩
    have hcap:=xing_mod_cap_reduction p H K F V hp hj hjp hf (fun j hj=>Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1)
    refine ⟨p,Nat.mem_primesLE.mpr ⟨hpM,hp⟩,?_⟩
    dsimp
    rw [hmax]
    exact ⟨he,hy,hH,hj.trans hKJ,hj.trans_lt hjp,fun h=>hbad (hcap.mpr h)⟩
  · rintro ⟨p,hp,he,hy,hH,hHJ,hHp,hbad⟩
    have hpr: p.Prime:=(Nat.mem_primesLE.mp hp).2
    have hQ:p^Nat.log p M≤M:=Nat.pow_log_le_self p (by have :=(Nat.mem_primesLE.mp hp).1;have :=hpr.pos;omega)
    exact ⟨p,Nat.log p M,M/p^Nat.log p M,hpr,he,hy,hQ,hH,hHJ,le_rfl,hHp,hbad⟩

#print axioms xing_mod_reject_reduced
end
end Erdos287
