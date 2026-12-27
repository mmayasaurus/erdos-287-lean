import ActualLCMGridBoundary
open scoped BigOperators
namespace Erdos287

theorem maximalCarrier_card_bound (J:Finset ℕ) (q e H:ℕ) (hq:0<q)
    (hJ:∀ j∈J,0<j ∧ j≤H) :
    (maximalCarrierPool J q e).card≤H/q^e := by
  classical
  let U:=maximalCarrierPool J q e
  have hq0:0<q^e:=Nat.pow_pos hq
  have hsub:U.image (fun j=>j/q^e)⊆Finset.Icc 1 (H/q^e):=by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hjJ,hjd⟩:=Finset.mem_filter.mp hj
    have hp:=hJ j hjJ
    have hpos:0<j/q^e:=by
      apply Nat.div_pos (Nat.le_of_dvd hp.1 hjd) hq0
    exact Finset.mem_Icc.mpr ⟨hpos,Nat.div_le_div_right hp.2⟩
  have hinj:Set.InjOn (fun j:ℕ=>j/q^e) ↑U:=by
    intro a ha b hb hab
    change a/q^e=b/q^e at hab
    have ha':q^e∣a:=(Finset.mem_filter.mp ha).2
    have hb':q^e∣b:=(Finset.mem_filter.mp hb).2
    calc
      a=(a/q^e)*q^e:=(Nat.div_mul_cancel ha').symm
      _=(b/q^e)*q^e:=by rw [hab]
      _=b:=Nat.div_mul_cancel hb'
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Nat.card_Icc] at hcard
  simpa [U] using hcard

theorem large_carrier_free_fraction (J:Finset ℕ) (q e H:ℕ) (hq:0<q)
    (hJ:∀ j∈J,0<j ∧ j≤H) (hN:H≤4*J.card) (he:8≤q^e) :
    H≤8*(J\maximalCarrierPool J q e).card := by
  have hc:=maximalCarrier_card_bound J q e H hq hJ
  have hm:(maximalCarrierPool J q e).card*8≤H:=by
    have h1:=Nat.mul_le_mul_right (q^e) hc
    have h2:=Nat.div_mul_le_self H (q^e)
    nlinarith
  have hsub:maximalCarrierPool J q e⊆J:=Finset.filter_subset _ _
  have hsum:=Finset.card_sdiff_add_card_eq_card hsub
  omega
#print axioms maximalCarrier_card_bound
#print axioms large_carrier_free_fraction
end Erdos287
