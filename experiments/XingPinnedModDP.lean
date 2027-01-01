import XingTopRowModDP
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The exact residue test is stronger than the interval test:
it asks whether any optional subset reaches the pinned demand. -/
theorem xing_pinned_mod_dp (A U P:Finset ℕ) (a Y M p e K:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (he:0<e) (hpY:Y<p^e) (hpM:p^e≤M)
    (hK:M/p^e≤K) (hk:p>K) (hKM:K≤M)
    (hA:∀ n∈A,a≤n∧n≤M) (hAU:A⊆U) (hPA:P⊆A)
    (hpass:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    let I:=Finset.Icc 1 (M/p^e)
    let F:=I.filter fun j=>p^e*j∈P
    let V:=I.filter fun j=>p^e*j∈U
    let D:=Nat.lcmUpto K
    let L:=(V\F).sort (·≤·)
    (p-(∑ j∈F,D/j)%p)%p∈xingTopModDP p (fun j=>D/j) L := by
  dsimp
  let I:=Finset.Icc 1 (M/p^e)
  let F:=I.filter fun j=>p^e*j∈P
  let V:=I.filter fun j=>p^e*j∈U
  let S:=I.filter fun j=>p^e*j∈A
  let D:=Nat.lcmUpto K
  let L:=(V\F).sort (·≤·)
  have hFS:F⊆S:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hPA (Finset.mem_filter.mp hj).2⟩
  have hSV:S⊆V:=fun j hj=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hAU (Finset.mem_filter.mp hj).2⟩
  have hsub:S\F⊆L.toFinset:=by
    dsimp [L]
    rw [Finset.sort_toFinset]
    exact fun j hj=>Finset.mem_sdiff.mpr ⟨hSV (Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩
  have hn:L.Nodup:=Finset.sort_nodup _ _
  have hd:=xing_top_mod_dp_sound p (fun j=>D/j) L (S\F) hn hsub
  have hh:=xing_lcm_top_row_numerator A a Y M p e K ha hY0 hY hp he hpY hpM hK hk hKM hA hpass
  have hs:=Finset.sum_sdiff (f:=fun j:ℕ=>D/j) hFS
  let x:=∑ j∈F,D/j
  let y:=∑ j∈S\F,D/j
  have hxy:p∣x+y:=by
    rw [add_comm]
    change p∣(∑ j∈S\F,D/j)+(∑ j∈F,D/j)
    rwa [hs]
  have hm: (x%p+y%p)%p=0:=by rw [←Nat.add_mod];exact Nat.dvd_iff_mod_eq_zero.mp hxy
  have hxx:=Nat.mod_lt x hp.pos
  have hyy:=Nat.mod_lt y hp.pos
  have hsum:x%p+y%p=0∨x%p+y%p=p:=by
    obtain ⟨c,hc⟩:=Nat.dvd_iff_mod_eq_zero.mpr hm
    by_cases hzero:c=0
    · left;simpa [hzero] using hc
    · right
      have hc1:c=1:=by
        by_contra! hc1
        have h2:=Nat.mul_le_mul_left p (show 2≤c by omega)
        omega
      simpa [hc1] using hc
  have heq:y%p=(p-x%p)%p:=by
    rcases hsum with h|h
    · have hx:x%p=0:=by omega
      have hy:y%p=0:=by omega
      simp [hx,hy]
    · have h:p-x%p=y%p:=by omega
      rw [h,Nat.mod_mod]
  change y%p∈xingTopModDP p _ L at hd
  rw [heq] at hd
  exact hd

#print axioms xing_pinned_mod_dp
end
end Erdos287
