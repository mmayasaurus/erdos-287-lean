import XingThreePartnerMass
open scoped BigOperators
namespace Erdos287
open Classical

/-- For a largest prime power Q in the changed support, two partners
must fit in M. Existence of a changed site therefore forces
three available multiples of Q, excluding the top third band. -/
theorem xing_exchange_top_third_exclusion (S:Finset ℕ) (pos:ℕ→Bool) (M K p e:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M) (hK:¬p^e∣K)
    (hbig:M<3*p^e) (hprime:4<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    ∀ n∈S,¬p^e∣n := by
  intro n hn hd
  have h3:=xing_short_exchange_three_carriers S pos K p e n hp he hn hd
    (fun n hn=>(hS n hn).1) hK (fun m hm _=>by
      have hh:m/p^e<3:=(Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by simpa [Nat.mul_comm] using (hS m hm).2.trans_lt hbig)
      omega) hgrid
  let F:=S.filter fun m=>p^e∣m
  have hf:F⊆({p^e,2*p^e}:Finset ℕ):=by
    intro m hm
    obtain ⟨h,hd⟩:=Finset.mem_filter.mp hm
    obtain ⟨j,hj⟩:=hd
    have hm0:0<m:=(hS m h).1
    have hj0:0<j:=by
      by_contra! hh
      have hz:j=0:=by omega
      simp [hz] at hj
      omega
    have hj3:j<3:=by
      by_contra! hh
      have hmul:=Nat.mul_le_mul_left (p^e) hh
      rw [←hj,Nat.mul_comm] at hmul
      exact (not_le_of_gt hbig) (hmul.trans (hS m h).2)
    have hjopt:j=1∨j=2:=by omega
    rcases hjopt with rfl|rfl
    · simp [hj]
    · simp [hj,Nat.mul_comm]
  have hh:=Finset.card_le_card hf
  have hcard:({p^e,2*p^e}:Finset ℕ).card≤2:=Finset.card_insert_le _ _ |>.trans (by simp)
  change 3≤F.card at h3
  omega

#print axioms xing_exchange_top_third_exclusion
end Erdos287
