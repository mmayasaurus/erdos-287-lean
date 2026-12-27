import QuadrupleCoprime
open scoped BigOperators
namespace Erdos287

def signedRecip (b:Bool) (a:ℚ):ℚ:=if b then 1/a else -(1/a)

/-- In a narrow interval four distinct nonzero signed carriers
can cancel only with matching signs on both extremes and
opposite signs on the inner pair. -/
theorem narrow_quad_sign_pattern (a b c d:ℚ) (s t u v:Bool)
    (ha:0<a) (hab:a<b) (hbc:b<c) (hcd:c<d) (hspan:d≤3*a)
    (h:signedRecip s a+signedRecip t b+signedRecip u c+signedRecip v d=0):
    s=v∧t=u∧s≠t:=by
  have hb:0<b:=ha.trans hab
  have hc:0<c:=hb.trans hbc
  have hd:0<d:=hc.trans hcd
  have h0:=narrow_quad_no_singleton a b c d ha hab hbc hcd hspan
  have hpair:=ordered_quad_pairing a b c d ha hab hbc hcd
  have h1:1/b<1/a:=(div_lt_div_iff_of_pos_left (by norm_num) hb ha).mpr hab
  have h2:1/c<1/b:=(div_lt_div_iff_of_pos_left (by norm_num) hc hb).mpr hbc
  have h3:1/d<1/c:=(div_lt_div_iff_of_pos_left (by norm_num) hd hc).mpr hcd
  have h4:0<(1:ℚ)/d:=by positivity
  have h5:0<(1:ℚ)/c:=by positivity
  have h6:0<(1:ℚ)/b:=by positivity
  have h7:0<(1:ℚ)/a:=by positivity
  simp only [one_div] at h0 hpair h1 h2 h3 h4 h5 h6 h7
  cases s <;> cases t <;> cases u <;> cases v <;> simp [signedRecip,neg_div] at h ⊢ <;> try linarith [hpair.1,hpair.2]

/-- All restrictions together: in a narrow cofactor quadruple,
exact neutrality forces a shared factor within at least one
same-sign pair. -/
theorem narrow_quad_shared_factor (a b c d:ℕ) (s t u v:Bool)
    (ha:0<a) (hab:a<b) (hbc:b<c) (hcd:c<d) (hspan:d≤3*a)
    (h:signedRecip s a+signedRecip t b+signedRecip u c+signedRecip v d=0):
    s=v∧t=u∧s≠t∧(¬a.Coprime d∨¬b.Coprime c):=by
  have hp:=narrow_quad_sign_pattern a b c d s t u v
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hcd) (by exact_mod_cast hspan) h
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  by_contra! hcop
  have hs:(1:ℚ)/a+1/d=1/b+1/c:=by
    rcases hp with ⟨hsv,htu,hst⟩
    subst v;subst u
    cases s <;> cases t <;> simp_all [signedRecip,neg_div] <;> linarith
  have he:=quadruple_coprime_pairs_rigid a d b c ha (by omega) (by omega) (by omega) hcop.1 hcop.2 hs
  rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
#print axioms narrow_quad_sign_pattern
#print axioms narrow_quad_shared_factor
end Erdos287
