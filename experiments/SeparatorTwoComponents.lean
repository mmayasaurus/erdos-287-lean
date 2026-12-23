module
public import CoprimeRational
@[expose] public section
namespace Erdos287

/-- For a single separator and two nonempty components, the reduced
    denominators are coprime nontrivial factors whose product is the separator. -/
theorem single_separator_two_factors (d : Nat) (xs ys : List Nat)
    (hd : 1<d) (hx : xs≠[]) (hy : ys≠[])
    (hp : ∀ e∈xs, 0<e) (hq : ∀ e∈ys,0<e)
    (hc : (listLCM xs).Coprime (listLCM ys))
    (hs : unitSum ([d]++xs++ys)=1) :
    1<(unitSum xs).den ∧ 1<(unitSum ys).den ∧
    (unitSum xs).den.Coprime (unitSum ys).den ∧
    (unitSum xs).den*(unitSum ys).den=d := by
  let u := unitSum xs
  let v := unitSum ys
  have hup := unitSum_positive xs hx hp
  have hvp := unitSum_positive ys hy hq
  have hdpos : 0 < d := by omega
  have huvp : 0 < unitSum [d] := unitSum_positive _ (by simp) (by simp [hdpos])
  rw [unitSum_append,unitSum_append] at hs
  have hu1 : u < 1 := by change 0<u at hup;change 0<v at hvp;change unitSum [d]+u+v=1 at hs;linarith
  have hv1 : v < 1 := by change 0<u at hup;change 0<v at hvp;change unitSum [d]+u+v=1 at hs;linarith
  have hux : 1<u.den := by
    by_contra h
    have hm := positive_rational_grid_mass u u.den hup (dvd_refl _) u.den_pos
    have hn : u.den=1 := by have := u.den_pos;omega
    rw [hn,Nat.cast_one,one_mul] at hm
    exact (not_le_of_gt hu1) hm
  have hvy : 1<v.den := by
    by_contra h
    have hm := positive_rational_grid_mass v v.den hvp (dvd_refl _) v.den_pos
    have hn : v.den=1 := by have := v.den_pos;omega
    rw [hn,Nat.cast_one,one_mul] at hm
    exact (not_le_of_gt hv1) hm
  have hud := reduced_den_divides_common_multiple xs _ (listLCM_pos xs hp) hp
    (fun d hd => dvd_listLCM _ _ hd)
  have hvd := reduced_den_divides_common_multiple ys _ (listLCM_pos ys hq) hq
    (fun d hd => dvd_listLCM _ _ hd)
  have hcop := hc.coprime_dvd_left hud |>.coprime_dvd_right hvd
  have hcomp : unitSum [d] + unitSum (xs++ys)=1 := by rw [unitSum_append];linarith
  have htot : unitSum ([d]++[xs,ys].flatten)=1 := by
    rw [unitSum_append]
    simpa using hcomp
  have hpair : [xs,ys].Pairwise (fun a b => (listLCM a).Coprime (listLCM b)) := by simpa using hc
  have hpos : ∀ b ∈ [xs,ys], ∀ x ∈ b, 0 < x := by
    intro b hb
    simp at hb
    rcases hb with rfl | rfl <;> assumption
  have hprod := single_separator_identity d [xs,ys] hdpos hpair hpos htot
  simpa [u,v] using (show 1<u.den ∧ 1<v.den ∧ u.den.Coprime v.den ∧ u.den*v.den=d from
    ⟨hux,hvy,hcop,by simpa [u,v] using hprod⟩)

theorem prime_power_no_separator (p e : Nat) (xs ys : List Nat)
    (hp : p.Prime) (he : 0<e)
    (hx : xs≠[]) (hy : ys≠[])
    (hpx : ∀ d∈xs, 0<d) (hpy : ∀ d∈ys,0<d)
    (hc : (listLCM xs).Coprime (listLCM ys))
    (hs : unitSum ([p^e]++xs++ys)=1) : False := by
  have h1 := Nat.one_lt_pow he.ne' hp.one_lt
  obtain ⟨ha,hb,hco,hm⟩ := single_separator_two_factors (p^e) xs ys h1 hx hy hpx hpy hc hs
  have hpa : (unitSum xs).den ∣ p^e := by rw [←hm];exact Nat.dvd_mul_right _ _
  have hpb : (unitSum ys).den ∣ p^e := by rw [←hm];exact Nat.dvd_mul_left _ _
  obtain ⟨a,ha',hda⟩ := (Nat.dvd_prime_pow hp).mp hpa
  obtain ⟨b,hb',hdb⟩ := (Nat.dvd_prime_pow hp).mp hpb
  have ha0 : a≠0 := by intro h;rw [h,pow_zero] at hda;omega
  have hb0 : b≠0 := by intro h;rw [h,pow_zero] at hdb;omega
  have hpa' : p ∣ (unitSum xs).den := by rw [hda]; simpa using (show p^1 ∣ p^a from pow_dvd_pow p (by omega))
  have hpb' : p ∣ (unitSum ys).den := by rw [hdb]; simpa using (show p^1 ∣ p^b from pow_dvd_pow p (by omega))
  have hh := Nat.dvd_gcd hpa' hpb'
  rw [show (unitSum xs).den.gcd (unitSum ys).den=1 from hco] at hh
  exact hp.ne_one (Nat.dvd_one.mp hh)

#print axioms single_separator_two_factors
#print axioms prime_power_no_separator
end Erdos287
