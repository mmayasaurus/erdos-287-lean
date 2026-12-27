import ActualTripleExact
open scoped BigOperators
namespace Erdos287

/-- A three-carrier maximal layer can be grid-neutral at very
large p only by genuinely mixed changes, never all positive. -/
theorem positive_three_carrier_impossible (S:Finset ℕ) (p e a b c K H:ℕ)
    (hp:p.Prime) (he:0<e)
    (ha:0<a∧a<p∧a≤H) (hb:0<b∧b<p∧b≤H) (hc:0<c∧c<p∧c≤H)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (h1:p^e*a∈S) (h2:p^e*b∈S) (h3:p^e*c∈S)
    (hS:∀ n∈S,0<n)
    (hother:∀ n∈S,n≠p^e*a→n≠p^e*b→n≠p^e*c→¬p^e∣n)
    (hK:¬p^e∣K) (hg:(gridMass S).den∣K)
    (hsize:3*H^2<p):False:=by
  have hg':(signedGridMass S (fun _=>true)).den∣K:=by simpa [signedGridMass,gridMass] using hg
  have h:=actual_three_carrier_exact_zero S (fun _=>true) p e a b c K H hp he ha hb hc hab hac hbc h1 h2 h3 hS hother hK hg' hsize
  have hpos:0<gridMass {p^e*a,p^e*b,p^e*c}:=by
    unfold gridMass
    apply Finset.sum_pos
    · intro n hn
      have hnS:n∈S:=by simp at hn;rcases hn with rfl|rfl|rfl <;> assumption
      have hh:(0:ℚ)<n:=by exact_mod_cast hS n hnS
      positivity
    · exact ⟨p^e*a,by simp⟩
  have heq:gridMass {p^e*a,p^e*b,p^e*c}=0:=by simpa [signedGridMass,gridMass] using h
  linarith
#print axioms positive_three_carrier_impossible
end Erdos287
