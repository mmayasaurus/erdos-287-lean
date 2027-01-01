import XingThreePartnerMass
open scoped BigOperators
namespace Erdos287

/-- The two copies of large prime 101 at the first two multiples
cannot cancel either with the same or opposite sign on the 60-grid.
Any such change must include a third carrier. -/
theorem xing_two_101_sites_frozen (S:Finset ℕ) (pos:ℕ→Bool)
    (hS:∀ n∈S,0<n∧n≤302)
    (hgrid:(xingSignedGridMass S pos).den∣60):
    ∀ n∈S,¬101∣n := by
  intro n hn hd
  have h3:=xing_short_exchange_three_carriers S pos 60 101 1 n (by decide) (by decide) hn
    (by simpa using hd) (fun m hm=>(hS m hm).1) (by decide)
    (by
      intro m hm hdiv
      have hle:m/101≤302/101:=Nat.div_le_div_right (hS m hm).2
      norm_num at hle ⊢
      omega) hgrid
  have hsub: (S.filter fun m=>101^1∣m)⊆({101,202}:Finset ℕ):=by
    intro m hm
    obtain ⟨hmS,hd⟩:=Finset.mem_filter.mp hm
    obtain ⟨j,hj⟩:=hd
    norm_num at hj
    have hbounds:=hS m hmS
    have hj0:0<j:=by omega
    have hj2:j≤2:=by omega
    have hopt:j=1∨j=2:=by omega
    rcases hopt with h|h <;> simp [hj,h]
  have hcount:=Finset.card_le_card hsub
  norm_num at hcount
  norm_num at h3
  omega

#print axioms xing_two_101_sites_frozen
end Erdos287
