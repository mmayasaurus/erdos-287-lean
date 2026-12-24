module
public import CutFrontierBarrier
public import AnchoredRowJoin
@[expose] public section
namespace Erdos287

/-- Gap implications can be expressed as required and forbidden
sets in a single anchored residue test. Forbidden sites are
removed from the reference list, and required sites disable
the omission transition. -/
theorem anchored_forbidden_required (A B Dsites F Req : List Nat)
    (D p e : Nat) (hp : p.Prime) (he : 0<e) (hD : 0<D)
    (hA : ∀ d∈A,0<d ∧ d∣D) (hB : ∀ d∈B,0<d ∧ d∣D)
    (hordB : B.Pairwise (· < ·)) (hordD : Dsites.Pairwise (· < ·))
    (hsub : ∀ d∈B,p^e∣d→d∈Dsites)
    (hF : ∀ d∈F,d∉B) (hreq : ∀ r ∈ Req, r ∈ Dsites → r ∈ B ∧ p^e ∣ r)
    (hcheck : (requestBits (p^(D.factorization p+1-e)) D Req
      (Dsites.filter (fun d=>decide (d∉F)))).testBit
      ((p^(D.factorization p+1-e)-(A.map (fun d=>D/d)).sum%p^(D.factorization p+1-e))%p^(D.factorization p+1-e))=false)
    (hs : unitSum (A++B)=1) : False := by
  apply compressed_state_forced_sites A B (Dsites.filter (fun d=>decide (d∉F))) Req D p e
    hp he hD hA hB hordB (hordD.filter _) _ _ hcheck hs
  · intro d hd hdiv
    exact List.mem_filter.mpr ⟨hsub d hd hdiv,decide_eq_true (fun h=>hF d h hd)⟩
  · intro r hr hd
    exact hreq r hr (List.mem_filter.mp hd).1

/-- If insisting that one candidate is selected makes the
anchored row impossible, that candidate must be omitted. -/
theorem force_omission_anchored (A B Dsites F Req : List Nat)
    (D p e c : Nat) (hp : p.Prime) (he : 0<e) (hD : 0<D)
    (hA : ∀ d∈A,0<d ∧ d∣D) (hB : ∀ d∈B,0<d ∧ d∣D)
    (hordB : B.Pairwise (· < ·)) (hordD : Dsites.Pairwise (· < ·))
    (hsub : ∀ d∈B,p^e∣d→d∈Dsites)
    (hF : ∀ d∈F,d∉B) (hreq : ∀ r ∈ Req, r ∈ Dsites → r ∈ B ∧ p^e ∣ r)
    (hc : p^e∣c)
    (hcheck : (requestBits (p^(D.factorization p+1-e)) D (c::Req)
      (Dsites.filter (fun d=>decide (d∉F)))).testBit
      ((p^(D.factorization p+1-e)-(A.map (fun d=>D/d)).sum%p^(D.factorization p+1-e))%p^(D.factorization p+1-e))=false)
    (hs : unitSum (A++B)=1) : c∉B := by
  intro h
  apply anchored_forbidden_required A B Dsites F (c::Req) D p e
    hp he hD hA hB hordB hordD hsub hF _ hcheck hs
  intro r hr hd
  rcases List.mem_cons.mp hr with h'|h'
  · subst r
    exact ⟨h,hc⟩
  · exact hreq r h' hd

/-- If excluding one candidate destroys every permitted row
completion then the site must be selected. -/
theorem force_inclusion_anchored (A B Dsites F Req : List Nat)
    (D p e c : Nat) (hp : p.Prime) (he : 0<e) (hD : 0<D)
    (hA : ∀ d∈A,0<d ∧ d∣D) (hB : ∀ d∈B,0<d ∧ d∣D)
    (hordB : B.Pairwise (· < ·)) (hordD : Dsites.Pairwise (· < ·))
    (hsub : ∀ d∈B,p^e∣d→d∈Dsites)
    (hF : ∀ d∈F,d∉B) (hreq : ∀ r ∈ Req, r ∈ Dsites → r ∈ B ∧ p^e ∣ r)
    (hcheck : (requestBits (p^(D.factorization p+1-e)) D Req
      (Dsites.filter (fun d=>decide (d∉c::F)))).testBit
      ((p^(D.factorization p+1-e)-(A.map (fun d=>D/d)).sum%p^(D.factorization p+1-e))%p^(D.factorization p+1-e))=false)
    (hs : unitSum (A++B)=1) : c∈B := by
  by_contra h
  apply anchored_forbidden_required A B Dsites (c::F) Req D p e
    hp he hD hA hB hordB hordD hsub _ hreq hcheck hs
  intro r hr
  rcases List.mem_cons.mp hr with h'|h'
  · subst r
    exact h
  · exact hF r h'

#print axioms anchored_forbidden_required
#print axioms force_omission_anchored
#print axioms force_inclusion_anchored
end Erdos287

namespace Erdos287
def prunePrefix102 : List Nat := [40,42,44]
def pruneD102 : Nat := 7041757898200960193617914702466542659236800
/-- An exact two-row propagation: residue 13 excludes 65,
the gap rule requires 66, which in the 11-row then requires
55. The final inclusion was not forced by the 11-row alone. -/
theorem prune_chain_fixture102 (B : List Nat)
    (ho : B.Pairwise (· < ·)) (hb : ∀ d∈B,45≤d ∧ d≤102)
    (hg : ∀ n,45≤n→n<102→n∈B∨n+1∈B)
    (hs : unitSum (prunePrefix102++B)=1) :
    65∉B ∧ 66∈B ∧ 55∈B := by
  have hposB : ∀ d∈B,0<d ∧ d∣pruneD102 := fun d hd=>
    (show ∀ n∈Finset.Icc 45 102,0<n ∧ n∣pruneD102 by decide +kernel) d (Finset.mem_Icc.mpr (hb d hd))
  have h65 := force_omission_anchored prunePrefix102 B [52,65,78,91] [] [] pruneD102 13 1 65
    (by decide) (by decide) (by decide) (by decide +kernel) hposB ho (by decide)
    (fun d hd hdiv=> (show ∀ n∈Finset.Icc 45 102,13^1∣n→ n∈([52,65,78,91]:List Nat) by decide +kernel)
      d (Finset.mem_Icc.mpr (hb d hd)) hdiv)
    (by simp) (by simp) (by decide) (by decide +kernel) hs
  have h66 : 66∈B := (hg 65 (by decide) (by decide)).resolve_left h65
  have h55 := force_inclusion_anchored prunePrefix102 B [55,66,77,88,99] [] [66] pruneD102 11 1 55
    (by decide) (by decide) (by decide) (by decide +kernel) hposB ho (by decide)
    (fun d hd hdiv=> (show ∀ n∈Finset.Icc 45 102,11^1∣n→ n∈([55,66,77,88,99]:List Nat) by decide +kernel)
      d (Finset.mem_Icc.mpr (hb d hd)) hdiv)
    (by simp)
    (by intro r hr hd; simp at hr;subst r; exact ⟨h66,by decide⟩)
    (by decide +kernel) hs
  exact ⟨h65,h66,h55⟩

#print axioms prune_chain_fixture102
end Erdos287

namespace Erdos287
theorem prune_fixture11_independent_alternatives :
    [77]∈anchoredRowPatterns prunePrefix102 11 [55,66,77,88,99] ∧
    [55,66,77]∈anchoredRowPatterns prunePrefix102 11 [55,66,77,88,99] := by decide +kernel
#print axioms prune_fixture11_independent_alternatives
end Erdos287

namespace Erdos287
theorem forced_future_mass (A B R : List Nat)
    (hnd : R.Nodup) (hsub : ∀ d∈R,d∈B)
    (hs : unitSum (A++B)=1) : unitSum R≤1-unitSum A := by
  have h := rat_weighted_domination (fun d=>(1:Rat)/d) R B hnd hsub
    (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
  change unitSum R≤unitSum B at h
  rw [unitSum_append] at hs
  linarith

/-- Forced mass is not merely a real approximation: an exact
rational inequality can close the remaining budget before any
more prime-state search. -/
theorem prune_inclusion_by_mass (A B R : List Nat) (d : Nat)
    (hnd : (d::R).Nodup) (hsub : ∀ x∈R,x∈B)
    (hs : unitSum (A++B)=1) (hm : 1-unitSum A<unitSum (d::R)) : d∉B := by
  intro hd
  have h : ∀ x∈d::R,x∈B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hd
    · exact hsub x hx
  exact (not_le_of_gt hm) (forced_future_mass A B (d::R) hnd h hs)

#print axioms forced_future_mass
#print axioms prune_inclusion_by_mass
end Erdos287
