import HighMaskMaximal
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
namespace Erdos287
/-- At cardinality-maximal high-compatible masks all omitted
same-row subsets have nonzero normalized residue whenever they
are invisible outside that row. This gives an exact target
(negate the residue of one omitted prime) to rule out. -/
theorem maximal_omission_missing_target {R:Type*} {G:R→Type*} [∀ r,AddCommGroup (G r)]
    [DecidableEq R] {U S:Finset ℕ} {geom:Finset ℕ→Prop}
    (row:ℕ→R) (w:(r:R)→ℕ→G r) (t:(r:R)→G r)
    (hsupport:∀ r d,row d ≠ r→ w r d=0)
    (hS:S⊆U) (hg:geom S)
    (hmono:∀ A B:Finset ℕ,A⊆B→B⊆U→geom A→geom B)
    (hrow:∀ r,∑ d∈S,w r d=t r)
    (hm:∀ T⊆U,geom T→(∀ r,∑ d∈T,w r d=t r)→T.card≤S.card)
    (r:R) (H:Finset ℕ) (hH:H⊆U\S) (hR:∀ d∈H,row d=r)
    (d:ℕ) (hd:d∈H):
    ∀ T⊆H.erase d,∑ e∈T,w r e ≠ -w r d := by
  classical
  intro T hT hsum
  have hdT:d∉T:=fun h=>(Finset.mem_erase.mp (hT h)).1 rfl
  have hsub:insert d T⊆H:=Finset.insert_subset hd (hT.trans (Finset.erase_subset _ _))
  have hne:(insert d T).Nonempty:=Finset.insert_nonempty _ _
  have hnz:=maximal_mask_row_zero_free row w t hsupport hS hg hmono hrow hm (hsub.trans hH) hne r
    (fun x hx=>hR x (hsub hx))
  apply hnz
  rw [Finset.sum_insert hdT,hsum,add_neg_cancel]

#print axioms maximal_omission_missing_target
end Erdos287
