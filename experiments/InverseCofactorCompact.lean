import GreedyCompactReserve
import BoundedDigitRefine
open scoped BigOperators
namespace Erdos287

/-- A reserve whose cleared weights give distinct nonzero residues
can be compressed to one small pool supporting every digit. -/
theorem compact_digit_pool (p:ℕ) (hp:p.Prime) (C:Finset ℕ) (w:ℕ→ℕ) (n k H:ℕ)
    (hn:0<n) (hsize:2*k<C.card) (hcap:p≤1+n*(C.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) C)
    (hnz:∀ i∈C,(w i:ZMod p)≠0)
    (hH:∀ i∈C,w i≤H) :
    ∃ R⊆C,R.card≤2*k ∧ ∀ r<p,∃ S⊆R,(∑ i∈S,w i)%p=r ∧ ∑ i∈S,w i≤2*k*H := by
  classical
  letI : NeZero p:=⟨hp.ne_zero⟩
  let T:=C.image (fun i=>(w i:ZMod p))
  have hT:T.card=C.card:=Finset.card_image_of_injOn hinj
  have hzero:0∉T:=by
    intro h
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
    exact hnz i hi he
  obtain ⟨U,hU,hUc,hcover⟩:=compact_residue_cover p hp T hzero n k hn (by rwa [hT]) (by rwa [hT]) hpow
  let R:=C.filter (fun i=>(w i:ZMod p)∈U)
  have hR:R⊆C:=Finset.filter_subset _ _
  have he:R.image (fun i=>(w i:ZMod p))=U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp (hU hx)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  have hRc:R.card≤2*k := by
    rw [←Finset.card_image_of_injOn (hinj.mono hR),he]
    exact hUc
  refine ⟨R,hR,hRc,?_⟩
  intro r hr
  obtain ⟨V,hV,hvs⟩:=Finset.mem_image.mp (hcover (r:ZMod p))
  let S:=R.filter (fun i=>(w i:ZMod p)∈V)
  have hs:S⊆R:=Finset.filter_subset _ _
  have him:S.image (fun i=>(w i:ZMod p))=V := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      have hu:=Finset.mem_powerset.mp hV hx
      rw [←he] at hu
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  rw [←him,Finset.sum_image (hinj.mono (hs.trans hR)),←Nat.cast_sum] at hvs
  refine ⟨S,hs,?_,?_⟩
  · have hm: (∑ i∈S,w i)≡r [MOD p]:=(ZMod.natCast_eq_natCast_iff _ _ _).mp hvs
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hm
  · calc
      _ ≤ ∑ i∈S,H:=Finset.sum_le_sum (fun i hi=>hH i (hR (hs hi)))
      _ = S.card*H:=by simp
      _ ≤ _:=Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans hRc)

/-- The compact pool can be used even when the original reserve
has already been depleted by blocked sites. -/
theorem blocked_compact_digit_pool (p:ℕ) (hp:p.Prime) (C F:Finset ℕ) (w:ℕ→ℕ) (n k H:ℕ)
    (hn:0<n) (hsize:2*k+F.card<C.card) (hcap:p≤1+n*(C.card-F.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) C)
    (hnz:∀ i∈C,(w i:ZMod p)≠0)
    (hH:∀ i∈C,w i≤H) :
    ∃ R⊆C\F,R.card≤2*k ∧ ∀ r<p,∃ S⊆R,(∑ i∈S,w i)%p=r ∧ ∑ i∈S,w i≤2*k*H := by
  have hle:C.card≤(C\F).card+F.card := by
    have h := Finset.card_sdiff_add_card_inter (s:=C) (t:=F)
    have h2:=Finset.card_le_card (Finset.inter_subset_right : C∩F⊆F)
    omega
  apply compact_digit_pool p hp (C\F) w n k H hn (by omega) _ hpow
    (hinj.mono Finset.sdiff_subset) (fun i hi=>hnz i (Finset.mem_sdiff.mp hi).1)
    (fun i hi=>hH i (Finset.mem_sdiff.mp hi).1)
  exact hcap.trans (by
    have h:=Nat.mul_le_mul_left n (show C.card-F.card-2*k≤(C\F).card-2*k by omega)
    omega)
#print axioms compact_digit_pool
#print axioms blocked_compact_digit_pool
end Erdos287
