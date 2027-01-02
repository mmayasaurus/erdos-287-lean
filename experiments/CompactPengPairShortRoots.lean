import CompactPengPairRootError
import CompactPengPairStageSplit
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000

/-- Every squarefree root modulus up to N^(1/2) fits the actual
pointwise progression theorem, with explicit enlarged coefficient cost.
Longer moduli require a genuinely stronger distribution argument. -/
theorem compact_short_root_progression_error (n D L R:ℕ) (A:Fin (n+2)→ℕ)
    (u:ℝ→ℝ) (a h δ N E:ℝ) (W y q:ℕ)
    (hk:10^6≤n+2) (hD:0<D) (hDb:D≤2^((n+2)^10))
    (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hN:1<N) (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0) (hδ:δ+2*a≤1/1000)
    (hW:0<W) (hWb:(W:ℝ)≤N^(1/1000:ℝ)) (hA:compactSlopeConditions A W)
    (hNL:N≤L) (hLR:L≤R) (hq:Squarefree q) (hqN:(q:ℝ)≤N^(1/2:ℝ))
    (hE:0≤E) (hTh:compactThetaBound (A (compactJointOrder n (.inl 0))*L+1) (A (compactJointOrder n (.inl 0))*R+1) E):
    let i:=compactJointOrder n (.inl 0)
    let j:=compactJointOrder n (.inl 1)
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    |compactPairLogRootMass A W L R i j lam q-((R:ℝ)-L)*
      (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)|≤
      E*(∑ d∈lam.support,|lam d|)^2:=by
  let i:=compactJointOrder n (.inl 0)
  let j:=compactJointOrder n (.inl 1)
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  have hij:i≠j:=by intro H;have H':(Sum.inl (0:Fin 2):Fin 2 ⊕ Fin n)=Sum.inl 1 := (compactJointOrder n).injective H; simp at H'
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa [Nat.cast_add] using hcap
  have hsupp(d:Fin (n+2)→ℕ)(hd:d∈lam.support): (∀ j,Squarefree (d j))∧d i=1:=
    let h:=compact_capped_support_shape (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh hcap' hN he d hd
    ⟨h.1,h.2.1⟩
  have hprod(d:Fin (n+2)→ℕ)(hd:d∈lam.support):((∏ j,d j:ℕ):ℝ)≤N^(1/1000:ℝ):=
    (compact_capped_support_product u a h δ N W y ha ha' hh hcap hN hs he d hd).trans (Real.rpow_le_rpow_of_exponent_le hN.le hδ)
  have hQ(d f:Fin (n+2)→ℕ)(hd:d∈lam.support)(hf:f∈lam.support):
      A i*W*(∏ j',Nat.lcm (compactRootAugment d j q j') (f j'))≤A i*L+1:=by
    have haug:((∏ l,Nat.lcm (compactRootAugment d j q l) (f l)):ℝ)≤(q:ℝ)*((∏ l,Nat.lcm (d l) (f l):ℕ):ℝ):=by
      exact_mod_cast compact_root_augmented_product_bound d f j q
    have hprod':((∏ l,Nat.lcm (d l) (f l):ℕ):ℝ)≤N^(1/1000:ℝ)*N^(1/1000:ℝ):=
      (by exact_mod_cast compact_lcm_product_le d f : ((∏ l,Nat.lcm (d l) (f l):ℕ):ℝ)≤((∏ l,d l:ℕ):ℝ)*((∏ l,f l:ℕ):ℝ)).trans
        (mul_le_mul (hprod d hd) (hprod f hf) (by positivity) (by positivity))
    have hq':((W*(∏ l,Nat.lcm (compactRootAugment d j q l) (f l)):ℕ):ℝ)≤N:=by
      push_cast
      calc
        _≤N^(1/1000:ℝ)*(N^(1/2:ℝ)*(N^(1/1000:ℝ)*N^(1/1000:ℝ))):=mul_le_mul hWb
          (haug.trans (mul_le_mul hqN hprod' (by positivity) (by positivity))) (by positivity) (by positivity)
        _≤N:=by rw [←Real.rpow_add (by linarith:0<N),←Real.rpow_add (by linarith:0<N),←Real.rpow_add (by linarith:0<N)]
                exact (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)).trans_eq (Real.rpow_one _)
    have hn:W*(∏ l,Nat.lcm (compactRootAugment d j q l) (f l))≤L:=by exact_mod_cast hq'.trans hNL
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hn).trans (Nat.le_succ _)
  exact compact_log_root_error A W L R i j lam q hq hij hW hA hsupp hLR (fun d hd f hf=>hQ d f hd hf) E hE hTh
#print axioms compact_short_root_progression_error
end
end Erdos287.CompactPole
