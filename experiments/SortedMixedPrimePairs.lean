import OrientedMixedColumnMenu
open scoped BigOperators
namespace Erdos287
/-- The physical pair is sorted, preserving the correct sign in
the residue menu without imposing a direction on partner supply. -/
theorem sorted_mixed_column_pair_menu (M p j s W R:ℕ) (hp:p.Prime)
    (hs:0<s)(hsc:s.Coprime p)(hj:0<j∧j≤Nat.log p M)
    (J:Finset ℕ) (f:ℕ→ℕ) (hW:1<W) (hwp:2*W≤p)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(J.card:ℝ))
    (hN2:28*(R:ℝ)<J.card)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(J.card:ℝ)^3)
    (hinj:Set.InjOn (fun q=> (min (p^j*(s*q)) (f q),max (p^j*(s*q)) (f q))) J):
    let E:=J.image (fun q=>(min (p^j*(s*q)) (f q),max (p^j*(s*q)) (f q)))
    let b:=p^(Nat.log p M-j)
    let w:=fun v:ℕ×ℕ=>((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)
    (∀ v∈E,(b:ℤ)∣w v)∧
    ∀ t:ZMod p,∃ F⊆E,∑ v∈F,(↑(w v/(b:ℤ)):ZMod p)=t := by
  classical
  let g:=fun q:ℕ=>p^j*(s*q)
  let e:=fun q:ℕ=>(min (g q) (f q),max (g q) (f q))
  let b:=p^(Nat.log p M-j)
  let w:=fun v:ℕ×ℕ=>((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)
  let u:=fun q:ℕ=>w (g q,f q)
  obtain ⟨hd,hfull⟩:=mixed_prime_column_pair_coverage M p j s W R hp hs hsc hj J f hW hwp hJ hR hN hN2 hN3
  have hval:∀ q∈J,w (e q)=if f q < g q then -u q else u q:=by
    intro q hq
    by_cases h:f q < g q
    · dsimp [e,u,w]
      rw [min_eq_right h.le,max_eq_left h.le,if_pos h]
      ring
    · have h':g q≤f q:=by omega
      dsimp [e,u,w]
      rw [min_eq_left h',max_eq_right h',if_neg h]
  have hD:∀ q∈J,(b:ℤ)∣w (e q):=by
    intro q hq
    rw [hval q hq]
    split
    · exact dvd_neg.mpr (hd q hq)
    · exact hd q hq
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    exact hD q hq
  · intro t
    obtain ⟨F,hF,ht⟩:=signed_pair_menu_orientation p J (fun q=>(↑(u q/(b:ℤ)):ZMod p)) (fun q=>f q < g q) hfull t
    refine ⟨F.image e,Finset.image_subset_image hF,?_⟩
    rw [Finset.sum_image (hinj.mono hF)]
    rw [←ht]
    apply Finset.sum_congr rfl
    intro q hq
    change (↑(w (e q)/(b:ℤ)):ZMod p)=(if f q < g q then -(↑(u q/(b:ℤ)):ZMod p) else ↑(u q/(b:ℤ)))
    rw [hval q (hF hq)]
    split
    · rw [Int.neg_ediv_of_dvd (hd q (hF hq)),Int.cast_neg]
    · rfl
#print axioms sorted_mixed_column_pair_menu
end Erdos287
