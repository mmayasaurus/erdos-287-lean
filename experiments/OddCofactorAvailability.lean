import EventuallyModerateCoverage
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Count the odd sites of any terminal cofactor interval by
injecting a floor interval of integers into the odd sites. -/
theorem odd_terminal_card (u v:ℕ) :
    ((Finset.Icc u v).filter (fun c=>c%2=1)).card=(v+1)/2-u/2 := by
  classical
  let T:=Finset.Ico (u/2) ((v+1)/2)
  let S:=(Finset.Icc u v).filter (fun c=>c%2=1)
  have he:T.image (fun k=>2*k+1)=S:=by
    ext c
    constructor
    · intro hc
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hc
      obtain ⟨hlo,hhi⟩:=Finset.mem_Ico.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro hc
      obtain ⟨hI,hodd⟩:=Finset.mem_filter.mp hc
      obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hI
      exact Finset.mem_image.mpr ⟨c/2,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [←show T.image (fun k=>2*k+1)=((Finset.Icc u v).filter (fun c=>c%2=1)) from he,
    Finset.card_image_of_injOn (by intro a ha b hb hh;change 2*a+1=2*b+1 at hh;omega)]
  simp [T]

/-- If the endpoint lies at or below half the upper limit, at
least one quarter of the cofactor height is odd and eligible,
up to rounding. Removing a finite blocked set pays its cardinality. -/
theorem odd_row_after_blocking (a M p:ℕ) (hp:0<p) (ha:2*a≤M)
    (B:Finset ℕ) :
    M/p≤4*((((Finset.Icc ((a+p-1)/p) (M/p)).filter (fun c=>c%2=1))\B).card+B.card)+4 := by
  classical
  let S:=(Finset.Icc ((a+p-1)/p) (M/p)).filter (fun c=>c%2=1)
  have htop:(a+p-1)/p≤(M/p)/2+1:=by
    apply (Nat.div_le_iff_le_mul_add_pred hp).2
    have hdiv:=Nat.mod_add_div M p
    have hmd:=Nat.mod_lt M hp
    have hhalf:=Nat.mod_add_div (M/p) 2
    have hrem:=Nat.mod_lt (M/p) (by decide : 0<2)
    have hq:M/p≤2*((M/p)/2)+1:=by omega
    have hm:=Nat.mul_le_mul_left p hq
    have hdiv2:M< p*(M/p+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    have hm2:p*(M/p+1)≤2*(p*((M/p)/2+1)):=by
      have he:=Nat.mul_le_mul_left p (show M/p+1≤2*((M/p)/2+1) by omega)
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using he
    omega
  have hcard:S.card=(M/p+1)/2-((a+p-1)/p)/2:=odd_terminal_card _ _
  have hc:S.card≤(S\B).card+B.card:=by
    have hh:=Finset.card_sdiff_add_card_inter S B
    have hl:=Finset.card_le_card (show S∩B⊆B from Finset.inter_subset_right)
    omega
  change M/p≤4*((S\B).card+B.card)+4
  omega

/-- At most a small linear blocked fraction still leaves H/8 free
odd cofactors. This is the exact positional hypothesis in the
eventual full-target theorem. -/
theorem odd_row_eighth_available (a M p:ℕ) (hp:0<p) (ha:2*a≤M)
    (B:Finset ℕ) (hb:8*B.card+8≤M/p) :
    M/p≤8*(((Finset.Icc ((a+p-1)/p) (M/p)).filter (fun c=>c%2=1))\B).card := by
  have h:=odd_row_after_blocking a M p hp ha B
  omega
#print axioms odd_terminal_card
#print axioms odd_row_after_blocking
#print axioms odd_row_eighth_available
end Erdos287
