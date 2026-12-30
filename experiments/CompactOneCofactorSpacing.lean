import CompactLocalCarrierContact
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Two contacts sharing only the first cofactor and sign require a large
first exponent increment, independently of the second cofactor. -/
theorem one_cofactor_spacing (p q k l l' e f e' f' X Y:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hk:0<k)
    (hX:2≤X) (hY:Y<X*X)
    (he:X≤p^e) (hu:p^e'≤Y) (hf:X≤q^f) (hf':X≤q^f')
    (ha:e<e') (c:ℤ) (hc:c=1∨c= -1)
    (h1:(k:ℤ)*p^e-(l:ℤ)*q^f=c)
    (h2:(k:ℤ)*p^e'-(l':ℤ)*q^f'=c):False := by
  let a:=e'-e
  let v:=min f f'
  have hV:X≤q^v:=by
    dsimp [v];rcases le_total f f' with h|h
    · simpa [min_eq_left h] using hf
    · simpa [min_eq_right h] using hf'
  have hF:(q:ℤ)^v∣(q:ℤ)^f:=pow_dvd_pow _ (min_le_left _ _)
  have hF':(q:ℤ)^v∣(q:ℤ)^f':=pow_dvd_pow _ (min_le_right _ _)
  obtain ⟨r,hr⟩:=hF
  obtain ⟨s,hs⟩:=hF'
  have heq:e'=e+a:=by dsimp [a];omega
  rw [heq,pow_add,hs] at h2
  rw [hr] at h1
  have hd:c*((p:ℤ)^a-1)=(q:ℤ)^v*((l':ℤ)*s-(l:ℤ)*r*(p:ℤ)^a):=by
    nlinarith only [h2,congrArg (fun x:ℤ=>x*(p:ℤ)^a) h1]
  have hdp:(q:ℤ)^v∣(p:ℤ)^a-1:=by
    rcases hc with rfl|rfl
    · exact ⟨_,by simpa using hd⟩
    · refine ⟨-((l':ℤ)*s-(l:ℤ)*r*(p:ℤ)^a),?_⟩
      linarith
  have ha0:0<a:=by dsimp [a];omega
  have hpa:1<(p:ℤ)^a:=by exact_mod_cast (show 1<p^a from by simpa using Nat.pow_lt_pow_right hp.one_lt ha0)
  have hqv:0<(q:ℤ)^v:=by exact_mod_cast (pow_pos hq.pos v)
  have hle:(q:ℤ)^v≤(p:ℤ)^a-1:=Int.le_of_dvd (by omega) hdp
  have hle':q^v<p^a:=by exact_mod_cast (show (q:ℤ)^v<(p:ℤ)^a by omega)
  have hm:X*X≤p^e*p^a:=Nat.mul_le_mul he (hV.trans hle'.le)
  rw [←pow_add,←heq] at hm
  omega
#print axioms one_cofactor_spacing
end Erdos287.FreeLayerLift
