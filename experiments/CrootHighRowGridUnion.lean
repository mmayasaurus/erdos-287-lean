import CrootGridUnion
namespace Erdos287
open scoped BigOperators
noncomputable section
/-- A family of coprime high effective powers with pairwise products
above M has disjoint actual rows, not merely disjoint cofactor labels. -/
theorem croot_high_rows_disjoint (I:Finset ℕ) (R:ℕ→Finset ℕ) (M:ℕ)
    (hrow:∀ p∈I,∀ n∈R p,0<n∧n≤M∧p∣n)
    (hcop:∀ p∈I,∀ q∈I,p≠q→p.Coprime q∧M<p*q):
    ∀ p∈I,∀ q∈I,p≠q→Disjoint (R p) (R q):=by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro n hnp hnq
  obtain ⟨hn,hnM,hpd⟩:=hrow p hp n hnp
  have hqd: q∣n:=(hrow q hq n hnq).2.2
  obtain ⟨hc,hbig⟩:=hcop p hp q hq hne
  exact (not_le_of_gt hbig) ((Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd hpd hqd)).trans hnM)

theorem croot_disjoint_union_grid (I:Finset ℕ) (R:ℕ→Finset ℕ) (K:ℕ)
    (hdis:∀ p∈I,∀ q∈I,p≠q→Disjoint (R p) (R q))
    (hgrid:∀ p∈I,(crootMass (R p)).den∣K):
    (crootMass (I.biUnion R)).den∣K:=by
  classical
  induction I using Finset.induction_on with
  | empty => simp [crootMass]
  | insert p I hp ih =>
    have hd:Disjoint (R p) (I.biUnion R):=by
      apply Finset.disjoint_left.mpr
      intro n hn hm
      obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp hm
      have hne:p≠q:=fun he=>hp (he ▸ hq)
      exact Finset.disjoint_left.mp (hdis p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) hne) hn hnq
    rw [Finset.biUnion_insert]
    have he:crootMass (R p∪I.biUnion R)=crootMass (R p)+crootMass (I.biUnion R):=by
      unfold crootMass
      exact Finset.sum_union hd
    rw [he]
    exact croot_grid_add (hgrid p (Finset.mem_insert_self _ _))
      (ih (fun q hq r hr hn=>hdis q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr) hn)
          (fun q hq=>hgrid q (Finset.mem_insert_of_mem hq)))

/-- Simultaneously delete any number of high rows on common protected
parity, preserving the reduced denominator grid and bounding mass loss. -/
theorem croot_high_parity_grid_peel (S I:Finset ℕ) (R:ℕ→Finset ℕ)
    (a M K r:ℕ) (b:ℕ→ℚ)
    (hg:gapSafe S a M) (hsub:∀ p∈I,R p⊆S)
    (hrow:∀ p∈I,∀ n∈R p,0<n∧n≤M∧p∣n)
    (hcop:∀ p∈I,∀ q∈I,p≠q→p.Coprime q∧M<p*q)
    (hpar:∀ p∈I,∀ n∈R p,n%2=r)
    (hlocal:∀ p∈I,∀ n∈R p,a<n∧n<M∧n-1∈S\R p∧n+1∈S\R p)
    (hgridS:(crootMass S).den∣K) (hgrid:∀ p∈I,(crootMass (R p)).den∣K)
    (hb:∀ p∈I,crootMass (R p)≤b p):
    gapSafe (S\I.biUnion R) a M ∧ (crootMass (S\I.biUnion R)).den∣K ∧
      crootMass S-(∑ p∈I,b p)≤crootMass (S\I.biUnion R):=by
  have hp:=croot_parity_row_union_guards S I R a M r hlocal hpar
  have hS:I.biUnion R⊆S:=by
    intro n hn
    obtain ⟨p,hp,hn⟩:=Finset.mem_biUnion.mp hn
    exact hsub p hp hn
  have hpeel:=croot_protected_peel_rows S I R a M b hg hsub
    (fun h=>lt_irrefl _ (hp a h).1) (fun h=>lt_irrefl _ (hp M h).2.1) hp hb
  refine ⟨hpeel.1,?_,hpeel.2⟩
  have hD:=croot_disjoint_union_grid I R K (croot_high_rows_disjoint I R M hrow hcop) hgrid
  have he:crootMass (S\I.biUnion R)=crootMass S-crootMass (I.biUnion R):=
    croot_protected_union_mass S (I.biUnion R) hS
  rw [he]
  exact croot_grid_sub hgridS hD
#print axioms croot_high_rows_disjoint
#print axioms croot_disjoint_union_grid
#print axioms croot_high_parity_grid_peel
end
end Erdos287
