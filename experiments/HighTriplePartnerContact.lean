import HighTripleCycleTransfer
namespace Erdos287

/-- Two contacts at the two larger partners are impossible as well.
Their sum would be the other prime q, which divides their product
by harmonic neutrality, an immediate contradiction. -/
theorem high_neutral_partner_no_double_contact (p q M x y z b d:ℕ)
    (hq:q.Prime) (hhigh:M<p*q) (hx:0<x) (hxy:x<y) (hyz:y<z)
    (hz:p*z≤M) (hh:(1:ℚ)/x=1/y+1/z)
    (h1:adjacentSites (p*y) (q*b))
    (h2:adjacentSites (p*z) (q*d)):False:=by
  have hzq:z<q:=by
    by_contra! h
    exact not_le_of_gt hhigh ((Nat.mul_le_mul_left p h).trans hz)
  have hhq:y+z=q:=double_contact_cofactor_sum p q y b z d (by omega) hyz hzq h1 h2
  have hqx:(x:ℚ)≠0:=by exact_mod_cast hx.ne'
  have hqy:(y:ℚ)≠0:=by exact_mod_cast (show y≠0 by omega)
  have hqz:(z:ℚ)≠0:=by exact_mod_cast (show z≠0 by omega)
  field_simp at hh
  have hprod:x*(y+z)=y*z:=by
    have h:(x:ℚ)*((y:ℚ)+z)=y*z:=by linarith
    exact_mod_cast h
  have hd:q∣y*z:=by rw [←hprod,hhq];exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hd with h|h
  · have :=Nat.le_of_dvd (show 0<y by omega) h;omega
  · have :=Nat.le_of_dvd (show 0<z by omega) h;omega

/-- In a high neutral harmonic row, any two distinct sites cannot
both contact another high prime row, even one with arbitrary support. -/
theorem high_neutral_any_pair_no_double_contact (p q M x y z a c b d:ℕ)
    (hp:0<p) (hq:q.Prime) (hhigh:M<p*q) (hx:0<x) (hxy:x<y) (hyz:y<z)
    (hz:p*z≤M) (hh:(1:ℚ)/x=1/y+1/z)
    (ha:a∈({x,y,z}:Finset ℕ)) (hc:c∈({x,y,z}:Finset ℕ)) (hac:a<c)
    (h1:adjacentSites (p*a) (q*b)) (h2:adjacentSites (p*c) (q*d)):False:=by
  have hy:p*y≤M:=(Nat.mul_le_mul_left p hyz.le).trans hz
  simp at ha hc
  rcases ha with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;> try omega
  · exact high_neutral_triple_no_double_contact p q M a b c d z hp hq hhigh hx hxy (hxy.trans hyz) hy hz hyz.ne hh h1 h2
  · exact high_neutral_triple_no_double_contact p q M a b c d y hp hq hhigh hx (hxy.trans hyz) hxy hz hy hyz.ne' (by rw [add_comm]; exact hh) h1 h2
  · exact high_neutral_partner_no_double_contact p q M x a c b d hq hhigh hx hxy hyz hz hh h1 h2

/-- Even a single site cannot contact two distinct multiples of
the same prime q>2; such contacts would be separated by two. -/
theorem same_site_contact_unique (q u b d:ℕ) (hq:2<q)
    (h1:adjacentSites u (q*b)) (h2:adjacentSites u (q*d)):b=d:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hmul:=Nat.mul_le_mul_left q (show b+1≤d by omega)
    unfold adjacentSites at *
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> nlinarith
  · have hmul:=Nat.mul_le_mul_left q (show d+1≤b by omega)
    unfold adjacentSites at *
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> nlinarith

theorem high_neutral_contact_unique (p q M x y z a c b d:ℕ)
    (hp:0<p) (hq:q.Prime) (hq2:2<q) (hhigh:M<p*q) (hx:0<x)
    (hxy:x<y) (hyz:y<z) (hz:p*z≤M) (hh:(1:ℚ)/x=1/y+1/z)
    (ha:a∈({x,y,z}:Finset ℕ)) (hc:c∈({x,y,z}:Finset ℕ))
    (h1:adjacentSites (p*a) (q*b)) (h2:adjacentSites (p*c) (q*d)):
    a=c∧b=d:=by
  have he:a=c:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact high_neutral_any_pair_no_double_contact p q M x y z a c b d hp hq hhigh hx hxy hyz hz hh ha hc h h1 h2
    · exact high_neutral_any_pair_no_double_contact p q M x y z c a d b hp hq hhigh hx hxy hyz hz hh hc ha h h2 h1
  refine ⟨he,same_site_contact_unique q (p*a) b d hq2 h1 ?_⟩
  rwa [he]
#print axioms high_neutral_partner_no_double_contact
#print axioms high_neutral_contact_unique
end Erdos287
