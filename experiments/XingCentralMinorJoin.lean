import XingCentralCyclicPositive
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Since the zero frequency contributes one, nonnegativity of every
central frequency and a minor norm below one force an exact residue. -/
theorem xing_centered_target_from_tail (Q h:ℕ) [NeZero Q] (hh:64≤h)
    (S:Finset ℕ) (u:ℕ→ℝ) (r:ℤ)
    (hS:∀ n∈S,0<n∧n∣Q∧2^(3*h-1)≤n∧n≤2^(3*h))
    (hu:∀ n∈S,0≤u n∧u n≤1)
    (hr:∑ n∈S,u n/n=(r:ℝ)/Q)
    (hminor:(∑ t∈(Finset.univ:Finset (ZMod Q)).filter
      (fun t=>2^(7*h/4)≤t.valMinAbs.natAbs),
      ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖)<1):
    ∃ T⊆S,∑ n∈T,((Q/n:ℕ):ZMod Q)=(r:ZMod Q) := by
  classical
  let Major:Finset (ZMod Q):=Finset.univ.filter fun t=>t.valMinAbs.natAbs<2^(7*h/4)
  let F:ZMod Q→ℂ:=fun t=>ZMod.stdAddChar (-(t*(r:ZMod Q)))*
    ∏ n∈S,((u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q))+(1-(u n:ℂ)))
  let B:ℝ:=∑ t∈(Finset.univ:Finset (ZMod Q)).filter (fun t=>2^(7*h/4)≤t.valMinAbs.natAbs),
      ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖
  have h0:0∈Major:=by simp [Major,ZMod.valMinAbs_zero]
  have hF0:F 0=1:=by simp [F,AddChar.map_zero_eq_one]
  have hpos:∀ t∈Major,0≤(F t).re:=by
    intro t ht
    have H:=xing_central_cyclic_positive Q h hh S u r t hS hu hr (le_of_lt (Finset.mem_filter.mp ht).2)
    simpa [F,add_comm] using H
  have hmajor:(1:ℝ)≤(∑ t∈Major,F t).re:=by
    rw [Complex.re_sum]
    have hsplit:=Finset.sum_erase_add (s:=Major) (f:=fun t=>(F t).re) h0
    rw [hF0,Complex.one_re] at hsplit
    have hnn:0≤∑ t∈Major.erase 0,(F t).re:=Finset.sum_nonneg fun t ht=>hpos t (Finset.mem_of_mem_erase ht)
    linarith
  apply weighted_major_minor_target Q S (fun n=>((Q/n:ℕ):ZMod Q))
    (fun n=>1-(u n:ℂ)) (fun n=>(u n:ℂ)) (r:ZMod Q) Major B
  · exact (show B<1 from hminor).trans_le hmajor
  · change (∑ t∈Finset.univ\Major,‖F t‖)≤B
    have hset:Finset.univ\Major=(Finset.univ:Finset (ZMod Q)).filter
      (fun t=>2^(7*h/4)≤t.valMinAbs.natAbs):=by ext t;simp [Major]
    rw [hset]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t ht
    dsimp [F]
    rw [norm_mul]
    have hnorm:‖ZMod.stdAddChar (-(t*(r:ZMod Q)))‖=1:=by
      rw [←ZMod.coe_valMinAbs (-(t*(r:ZMod Q))),ZMod.stdAddChar_coe,Complex.norm_exp]
      simp [Complex.mul_re,Complex.div_re,Complex.normSq_natCast]
    rw [hnorm,one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro n hn
    ring

#print axioms xing_centered_target_from_tail
end Erdos287
