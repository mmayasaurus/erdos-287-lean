import XingUpperLayerReducedWeight
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Exact joint cancellation of the top r layers can be tested on
a small common cofactor grid. The modulus p^r retains all carries
between these layers. -/
theorem xing_upper_layer_pinned (A U P:Finset ℕ) (a Y M p r:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hr:0<r)
    (hrQ:r≤(if p=2 then Nat.log p M else Nat.log p M-Nat.log p Y))
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    let Q:=p^(Nat.log p M-r+1)
    let H:=M/Q
    let I:=Finset.Icc 1 H
    let F:=I.filter fun j=>Q*j∈P
    let V:=I.filter fun j=>Q*j∈U
    let D:=Nat.lcmUpto H
    (p^r-(∑ j∈F,D/j)%p^r)%p^r∈xingTopModDP (p^r) (fun j=>D/j) ((V\F).sort (·≤·)) := by
  dsimp
  let Q:=p^(Nat.log p M-r+1)
  let H:=M/Q
  let I:=Finset.Icc 1 H
  let F:=I.filter fun j=>Q*j∈P
  let V:=I.filter fun j=>Q*j∈U
  let D:=Nat.lcmUpto H
  let S:=I.filter fun j=>Q*j∈A
  let T:=A.filter fun n=>Q∣n
  have hQ:0<Q:=pow_pos hp.pos _
  have hrE:r≤Nat.log p M:=by split at hrQ <;> omega
  have hpos:∀ n∈A,0<n∧n≤M:=fun n hn=>⟨ha.trans_le (hA n hn).1,(hA n hn).2⟩
  have hT:∀ n∈T,0<n∧n≤M∧Q∣n:=by
    intro n hn
    obtain ⟨hnA,hd⟩:=Finset.mem_filter.mp hn
    exact ⟨(hpos n hnA).1,(hpos n hnA).2,hd⟩
  have hdiv:=xing_upper_layer_sum_div A Y M p r hp hY0 hY hrQ hpos hpass
  have hdiv':p^r∣∑ n∈T,(Q*D)/n:=(xing_upper_layer_rescale T M p r hp hr hrE hT).mp hdiv
  have hEq:T=S.image (fun j=>Q*j):=by
    ext n
    constructor
    · intro hn
      obtain ⟨h0,hm,j,hj⟩:=hT n hn
      have hj0:0<j:=by
        by_contra! hh
        have hz:j=0:=by omega
        simp [hz] at hj
        omega
      have hjH:j≤H:=(Nat.le_div_iff_mul_le hQ).2 (by rw [Nat.mul_comm,←hj];exact hm)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0,hjH⟩,by rw [←hj];exact (Finset.mem_filter.mp hn).1⟩,hj.symm⟩
    · intro hn
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,dvd_mul_right _ _⟩
  rw [hEq,Finset.sum_image (fun x hx y hy h=>Nat.eq_of_mul_eq_mul_left hQ h)] at hdiv'
  have hsum:∑ j∈S,(Q*D)/(Q*j)=∑ j∈S,D/j:=by
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.mul_div_mul_left _ _ hQ
  rw [hsum] at hdiv'
  have hFS:F⊆S:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hPA (Finset.mem_filter.mp hj).2⟩
  have hSV:S⊆V:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hAU (Finset.mem_filter.mp hj).2⟩
  exact (xing_mod_power_subset_choice (p^r) (fun j=>D/j) F V (pow_pos hp.pos _) (hFS.trans hSV)).mpr ⟨S,hSV,hFS,hdiv'⟩

#print axioms xing_upper_layer_pinned
end
end Erdos287
