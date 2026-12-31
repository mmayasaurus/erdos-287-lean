import CompactDemandGeometryTransfer
import CompactSupportedGrid
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A row of multiples p*i in a gap-two sum-one selection yields a
modular-zero cofactor row. We use a common multiple p*L with p∤L,
and only require the stated weight normalization for every denominator. -/
theorem short_prime_row_zero (p L:ℕ) [Fact p.Prime]
    (S R:Finset ℕ) (w:ℕ→ℕ)
    (hL:0 < L) (hcop:Nat.Coprime p L)
    (hpos:∀ d∈S,0 < d) (hdiv:∀ d∈S,d∣p*L)
    (hweights:∀ d∈S,(p*L)/d ≡ L*(if p∣d then w (d/p) else 0) [MOD p])
    (hR:(S.filter (fun d=>p∣d)).image (fun d=>d/p)⊆R)
    (h:(∑ d∈S,(1:ℚ)/d)=1):
    ∃ T⊆R, (∀ i∈R, p*i∈S→i∈T) ∧ p∣∑ i∈T,w i := by
  classical
  let A:=S.filter (fun d=>p∣d)
  let T:=A.image (fun d=>d/p)
  have hp:0 < p:=(Fact.out : p.Prime).pos
  have hPL:0 < p*L:=Nat.mul_pos hp hL
  have hsum:(∑ d∈S,(p*L)/d)=p*L:=by
    have he:(∑ d∈S,(1:ℚ)/d)=((∑ d∈S,(p*L)/d:ℕ):ℚ)/(p*L:ℕ):=by
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hh:(((p*L)/d:ℕ):ℚ)*(d:ℚ)=(p*L:ℕ):=by exact_mod_cast Nat.div_mul_cancel (hdiv d hd)
      rw [←show ((p*L:ℕ):ℚ)=(p:ℚ)*(L:ℚ) by push_cast; rfl]
      apply (div_eq_div_iff (show (d:ℚ)≠0 by exact_mod_cast (hpos d hd).ne') (show ((p*L:ℕ):ℚ)≠0 by exact_mod_cast hPL.ne')).mpr
      simpa [mul_comm] using hh.symm
    rw [h] at he
    have hq:((∑ d∈S,(p*L)/d:ℕ):ℚ)=(p*L:ℕ):=by
      have hh:=(eq_div_iff (show ((p*L:ℕ):ℚ)≠0 by exact_mod_cast hPL.ne')).mp he
      linarith
    exact_mod_cast hq
  have hz:p∣∑ d∈S,if p∣d then w (d/p) else 0:=
    (supported_grid_dvd_iff S p L _ hcop hweights).mp (by rw [hsum];exact dvd_mul_right p L)
  rw [←Finset.sum_filter] at hz
  have hi:Set.InjOn (fun d:ℕ=>d/p) A:=by
    intro a ha b hb he
    obtain ⟨_,hpa⟩:=Finset.mem_filter.mp ha
    obtain ⟨_,hpb⟩:=Finset.mem_filter.mp hb
    have h1:=Nat.div_mul_cancel hpa
    have h2:=Nat.div_mul_cancel hpb
    simpa [h1,h2] using congrArg (fun x:ℕ=>x*p) he
  refine ⟨T,hR,?_,?_⟩
  · intro i hi hmem
    apply Finset.mem_image.mpr
    exact ⟨p*i,Finset.mem_filter.mpr ⟨hmem,dvd_mul_right p i⟩,by rw [Nat.mul_div_cancel_left _ hp]⟩
  · change p∣∑ i∈A.image (fun d=>d/p),w i
    rw [Finset.sum_image hi]
    exact hz

#print axioms short_prime_row_zero
end Erdos287
