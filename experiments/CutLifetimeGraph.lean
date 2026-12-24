module
public import CutPersistence
public import BlockRationalTransport
public import GapRangeSecant
@[expose] public section
namespace Erdos287

/-- Several simultaneously active prime powers at a cut require
future carriers. If their pairwise products exceed the maximal
future site, they must be carried at distinct sites. -/
theorem distinct_future_carriers (A B Q : List Nat) (M : Nat)
    (hB : ∀ d∈B,0<d ∧ d≤M)
    (hs : unitSum (A++B)=1)
    (hactive : ∀ q∈Q,∃ p e,p.Prime ∧ 0<e ∧ q=p^e ∧ q∣(unitSum A).den)
    (hQ : Q.Nodup)
    (hdis : ∀ q∈Q,∀ r∈Q,q≠r→q.Coprime r ∧ M<q*r) :
    Q.length≤B.length := by
  classical
  have hcarrier : ∀ q∈Q,∃ d∈B,q∣d := by
    intro q hq
    obtain ⟨p,e,hp,he,rfl,hA⟩ := hactive q hq
    exact prefix_level_future_site A B p e hp he (fun d hd=>(hB d hd).1) hA hs
  let f : Nat→Nat := fun q=> if h : q∈Q then Classical.choose (hcarrier q h) else 0
  have hf : ∀ q∈Q,f q∈B ∧ q∣f q := by
    intro q hq
    simp only [f,dif_pos hq]
    exact Classical.choose_spec (hcarrier q hq)
  have hinj : ∀ a∈Q,∀ b∈Q,f a=f b→a=b := by
    intro a ha b hb he
    by_contra hn
    obtain ⟨hab,hlarge⟩ := hdis a ha b hb hn
    have ha' := hf a ha
    have hb' := hf b hb
    have hprod : a*b∣f a := hab.mul_dvd_of_dvd_of_dvd ha'.2 (he ▸ hb'.2)
    have hmax := hB _ ha'.1
    exact (not_le_of_gt hlarge) ((Nat.le_of_dvd hmax.1 hprod).trans hmax.2)
  have hnd : (Q.map f).Nodup := List.Nodup.map_on hinj hQ
  have hsub : ∀ d∈Q.map f,d∈B := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    exact (hf q hq).1
  simpa using (List.subperm_of_subset hnd hsub).length_le

/-- If each of a collection of active levels has a unique future
carrier in the allowed interval, those carriers are forced. -/
theorem unique_future_carrier_forced (A B : List Nat) (p e d : Nat)
    (hp : p.Prime) (he : 0<e) (hB : ∀ x∈B,0<x)
    (hA : p^e∣(unitSum A).den)
    (huniq : ∀ x∈B,p^e∣x→x=d)
    (hs : unitSum (A++B)=1) : d∈B := by
  obtain ⟨x,hx,hdiv⟩ := prefix_level_future_site A B p e hp he hB hA hs
  rwa [←huniq x hx hdiv]

#print axioms distinct_future_carriers
#print axioms unique_future_carrier_forced
end Erdos287

namespace Erdos287
/-- Cardinality requirement from a prime-level cut and maximal
future denominator gives a positive lower bound on future mass.
This can be combined with any upper bound on remaining mass. -/
theorem future_carrier_mass_floor (A B Q : List Nat) (M : Nat)
    (hM : 0<M) (hB : ∀ d∈B,0<d ∧ d≤M)
    (hs : unitSum (A++B)=1)
    (hactive : ∀ q∈Q,∃ p e,p.Prime ∧ 0<e ∧ q=p^e ∧ q∣(unitSum A).den)
    (hQ : Q.Nodup)
    (hdis : ∀ q∈Q,∀ r∈Q,q≠r→q.Coprime r ∧ M<q*r) :
    (Q.length:Rat)/M≤unitSum B := by
  have hc := distinct_future_carriers A B Q M hB hs hactive hQ hdis
  have hsum : ∀ L : List Nat,(∀ d∈L,0<d ∧ d≤M)→
      (L.length:Rat)/M≤unitSum L := by
    intro L
    induction L with
    | nil => simp [unitSum]
    | cons d L ih =>
      intro h
      have h1 := h d (by simp)
      have hd : (1:Rat)/M≤(1:Rat)/d := one_div_le_one_div_of_le
        (by exact_mod_cast h1.1) (by exact_mod_cast h1.2)
      have ht := ih (fun x hx=>h x (by simp [hx]))
      simp [unitSum,Nat.cast_add,add_div] at *
      linarith
  have h1 : (Q.length:Rat)/M≤(B.length:Rat)/M :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc) (by exact_mod_cast Nat.zero_le M)
  exact h1.trans (hsum B hB)

#print axioms future_carrier_mass_floor
end Erdos287

namespace Erdos287
theorem future_carrier_weighted_floor (A B Q : List Nat) (M : Nat) (U : Nat→Nat)
    (hB : ∀ d∈B,0<d ∧ d≤M)
    (hs : unitSum (A++B)=1)
    (hactive : ∀ q∈Q,∃ p e,p.Prime ∧ 0<e ∧ q=p^e ∧ q∣(unitSum A).den)
    (hQ : Q.Nodup)
    (hdis : ∀ q∈Q,∀ r∈Q,q≠r→q.Coprime r ∧ M<q*r)
    (hU : ∀ q∈Q,∀ d∈B,q∣d→d≤U q) :
    unitSum (Q.map U)≤unitSum B := by
  classical
  have hcarrier : ∀ q∈Q,∃ d∈B,q∣d := by
    intro q hq
    obtain ⟨p,e,hp,he,rfl,hA⟩ := hactive q hq
    exact prefix_level_future_site A B p e hp he (fun d hd=>(hB d hd).1) hA hs
  let f : Nat→Nat := fun q=> if h : q∈Q then Classical.choose (hcarrier q h) else 0
  have hf : ∀ q∈Q,f q∈B ∧ q∣f q := by
    intro q hq
    simp only [f,dif_pos hq]
    exact Classical.choose_spec (hcarrier q hq)
  have hinj : ∀ a∈Q,∀ b∈Q,f a=f b→a=b := by
    intro a ha b hb he
    by_contra hn
    obtain ⟨hab,hlarge⟩ := hdis a ha b hb hn
    have ha' := hf a ha
    have hb' := hf b hb
    have hprod : a*b∣f a := hab.mul_dvd_of_dvd_of_dvd ha'.2 (he ▸ hb'.2)
    have hmax := hB _ ha'.1
    exact (not_le_of_gt hlarge) ((Nat.le_of_dvd hmax.1 hprod).trans hmax.2)
  have hnd : (Q.map f).Nodup := List.Nodup.map_on hinj hQ
  have hsub : ∀ d∈Q.map f,d∈B := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    exact (hf q hq).1
  have hdom := rat_weighted_domination (fun d=>(1:Rat)/d) (Q.map f) B hnd hsub
    (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
  change unitSum (Q.map f)≤unitSum B at hdom
  have helper : ∀ L : List Nat,(∀ d∈L,0<f d ∧ f d≤U d)→
      unitSum (L.map U)≤unitSum (L.map f) := by
    intro L
    induction L with
    | nil => simp [unitSum]
    | cons a L ih =>
      intro h
      obtain ⟨hp,hle⟩ := h a (by simp)
      have h1 : (1:Rat)/(U a:Nat)≤(1:Rat)/(f a:Nat) :=
        one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hle)
      have h2 := ih (fun x hx=>h x (by simp [hx]))
      simp [unitSum] at *
      linarith
  exact (helper Q (fun q hq=>⟨(hB _ (hf q hq).1).1,hU q hq _ (hf q hq).1 (hf q hq).2⟩)).trans hdom

#print axioms future_carrier_weighted_floor
end Erdos287

namespace Erdos287
/-- A prefix debt whose only future carrier is a specific site
forces both that site's membership and mass. This permits an
exact sum over a list of distinct forced sites. -/
theorem unique_future_carrier_list_mass (A B F : List Nat)
    (hB : ∀ d∈B,0<d) (hF : F.Nodup)
    (hs : unitSum (A++B)=1)
    (hFactive : ∀ d∈F,∃ p e,p.Prime ∧ 0<e ∧
       p^e∣(unitSum A).den ∧ (∀ x∈B,p^e∣x→x=d)) :
    unitSum F≤unitSum B := by
  have hsub : ∀ d∈F,d∈B := by
    intro d hd
    obtain ⟨p,e,hp,he,hdiv,hu⟩ := hFactive d hd
    exact unique_future_carrier_forced A B p e d hp he hB hdiv hu hs
  exact rat_weighted_domination (fun d=>(1:Rat)/d) F B hF hsub
    (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))

/-- A lower bound on the future mass is equivalently an upper bound
on the accumulated prefix mass; negative residual slack implies
contradiction under the joint carrier constraints. -/
theorem cut_prefix_mass_cap (A B Q : List Nat) (M : Nat) (U : Nat→Nat)
    (hB : ∀ d∈B,0<d ∧ d≤M)
    (hs : unitSum (A++B)=1)
    (hactive : ∀ q∈Q,∃ p e,p.Prime ∧ 0<e ∧ q=p^e ∧ q∣(unitSum A).den)
    (hQ : Q.Nodup)
    (hdis : ∀ q∈Q,∀ r∈Q,q≠r→q.Coprime r ∧ M<q*r)
    (hU : ∀ q∈Q,∀ d∈B,q∣d→d≤U q) :
    unitSum A+unitSum (Q.map U)≤1 := by
  have h := future_carrier_weighted_floor A B Q M U hB hs hactive hQ hdis hU
  rw [unitSum_append] at hs
  linarith

#print axioms unique_future_carrier_list_mass
#print axioms cut_prefix_mass_cap
end Erdos287
