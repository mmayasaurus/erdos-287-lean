import XingTaggedSquarefreeLoss
open scoped BigOperators
namespace Erdos287

/-- Retain a target-prime-free tagged progression. The extra loss is
at most H/q+1, and vanishes when q divides the stride. -/
theorem xing_tag_avoid_prime_count (H u D q:ℕ) (hD:0<D) (hu:Odd u) (hc:u.Coprime D)
    (hq:q.Prime) (hq3:3≤q):
    (((Finset.range H).filter (fun i=>q∣u+2*D*i)).card:ℝ)≤(H:ℝ)/q+1 := by
  classical
  by_cases hd:q∣D
  · have hqU:¬q∣u:=by
      intro h
      have hg:q∣1:=by rw [←hc];exact Nat.dvd_gcd h hd
      have hh:=Nat.le_of_dvd (by decide : 0<1) hg; omega
    have he:(Finset.range H).filter (fun i=>q∣u+2*D*i)=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h: q∣u+2*D*i:=(Finset.mem_filter.mp hi).2
      have hh:q∣2*D*i:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) i
      exact hqU ((Nat.dvd_add_iff_left hh).mpr (by simpa [Nat.add_comm] using h))
    rw [he,Finset.card_empty]
    positivity
  · have hcop:Nat.Coprime (2*D) q:=by
      apply Nat.Coprime.symm
      exact hq.coprime_iff_not_dvd.mpr (fun h=>(hq.dvd_mul.mp h).elim (fun h=>by have hh:=Nat.le_of_dvd (by decide : 0<2) h;omega) hd)
    have hr:=sieve_coprime_progression_error H q (2*D) u hq.pos (by omega) hcop
    have hq':(((Finset.range H).filter (fun i=>q∣u+2*D*i)).card:ℚ)≤(H:ℚ)/q+1:=by linarith [(abs_lt.mp hr).2]
    have hcast:(((((Finset.range H).filter (fun i=>q∣u+2*D*i)).card:ℚ):ℝ))≤(((H:ℚ)/q+1:ℚ):ℝ):=(Rat.cast_le).mpr hq'
    simpa [Rat.cast_add,Rat.cast_div,Rat.cast_one] using hcast

/-- Squarefree, odd and q-free choices occupy at least 5/12 of the
class, up to the explicit square-root error. -/
theorem xing_tag_qfree_squarefree_pool (H u D M q:ℕ) (hD:0<D) (hu:Odd u)
    (hu0:0<u) (hc:u.Coprime D) (hM:∀ i<H,u+2*D*i≤M) (hq:q.Prime) (hq3:3≤q):
    (5:ℝ)*H/12≤(((Finset.range H).filter (fun i=>Squarefree (u+2*D*i)∧¬q∣u+2*D*i)).card:ℝ)+M.sqrt+1 := by
  classical
  let R:=Finset.range H
  let G:=R.filter (fun i=>Squarefree (u+2*D*i)∧¬q∣u+2*D*i)
  let B:=R.filter (fun i=>¬Squarefree (u+2*D*i))
  let P:=R.filter (fun i=>q∣u+2*D*i)
  have hsub:R⊆G∪(B∪P):=by
    intro i hi
    by_cases h:Squarefree (u+2*D*i)
    · by_cases hq':q∣u+2*D*i
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hq'⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h,hq'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩))
  have hn:H≤G.card+B.card+P.card:=by
    have hh: R.card≤(G∪(B∪P)).card:=Finset.card_le_card hsub
    have he:=Finset.card_union_le G (B∪P)
    have hf:=Finset.card_union_le B P
    simp [R] at hh;omega
  have hnr:(H:ℝ)≤(G.card:ℝ)+B.card+P.card:=by exact_mod_cast hn
  have hb:=xing_tag_squarefree_loss H u D M hD hu hu0 hc hM
  have hp:=xing_tag_avoid_prime_count H u D q hD hu hc hq hq3
  change (B.card:ℝ)≤(H:ℝ)/4+M.sqrt at hb
  change (P.card:ℝ)≤(H:ℝ)/q+1 at hp
  have hqr:(3:ℝ)≤q:=by exact_mod_cast hq3
  have hh:(H:ℝ)/q≤(H:ℝ)/3:=div_le_div_of_nonneg_left (by positivity) (by norm_num) hqr
  change (5:ℝ)*H/12≤(G.card:ℝ)+M.sqrt+1
  linarith

#print axioms xing_tag_avoid_prime_count
#print axioms xing_tag_qfree_squarefree_pool
end Erdos287
