import PengWidthColorLog
open scoped BigOperators
namespace Erdos287
/-- Even without bounding a translation at all, a completely
compatible label family of size m must have width exponential
in m (with an inessential factor of two at this stage). -/
theorem peng_width_clique_exponential (A:Finset ℕ) (u H:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a)
    (hH:0<H):
    2^(A.card-2)≤H := by
  have h:=peng_width_color_log A (fun _ _=>True) u H 1 hu hmax
    (fun a ha b hb h _=>hdiv a ha b hb h)
    (fun _ _ _ _ _=>True.intro)
    (fun S hS hInd=>Finset.card_le_one.mpr (fun a ha b hb=>by
      by_contra hne
      exact hInd a ha b hb hne True.intro))
  simp only [one_mul] at h
  have hk:A.card-2≤Nat.log 2 H:=by omega
  exact (Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_log_le_self 2 hH.ne')
#print axioms peng_width_clique_exponential
end Erdos287
