import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Every nonempty power fiber in a finite cyclic group has at most
j elements, not a bound exponential in the modulus. -/
theorem cyclic_power_fiber_budget {G:Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [IsCyclic G] (j:ℕ) (hj:0<j) (a:G):
    (Finset.univ.filter (fun x:G=>x^j=a)).card≤j := by
  classical
  let S:Finset G:=Finset.univ.filter (fun x:G=>x^j=a)
  by_cases h:S.Nonempty
  · obtain ⟨x,hx⟩:=h
    have hx':x^j=a:=(Finset.mem_filter.mp hx).2
    let f:G→G:=fun y=>y*x⁻¹
    have hsub:S.image f⊆Finset.univ.filter (fun z:G=>z^j=1):=by
      intro z hz
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
      have hy':y^j=a:=(Finset.mem_filter.mp hy).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp [f,mul_pow,hy',hx']
    have hinj:Function.Injective f:=by
      intro y z he
      simpa [f] using he
    change S.card≤j
    rw [←Finset.card_image_of_injective S hinj]
    exact (Finset.card_le_card hsub).trans (IsCyclic.card_pow_eq_one_le hj)
  · have he:S=∅:=Finset.not_nonempty_iff_eq_empty.mp h
    change S.card≤j
    simp [he]

theorem odd_prime_power_unit_fiber_budget (p e j:ℕ) [NeZero (p^e)] (hp:p.Prime) (hp2:p≠2)
    (he:0<e) (hj:0<j) (a:(ZMod (p^e))ˣ) :
    (Finset.univ.filter (fun x:(ZMod (p^e))ˣ=>x^j=a)).card≤j := by
  letI : NeZero (p^e) := ⟨(pow_pos hp.pos _).ne'⟩
  letI : IsCyclic (ZMod (p^e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  exact cyclic_power_fiber_budget j hj a

#print axioms cyclic_power_fiber_budget
#print axioms odd_prime_power_unit_fiber_budget
end Erdos287

namespace Erdos287
/-- Bounds on two factors' power fibers transport through a
multiplicative equivalence, and multiply. -/
theorem product_power_fiber_budget {G H K:Type*} [CommGroup G] [CommGroup H] [CommGroup K]
    [Fintype G] [Fintype H] [Fintype K] [DecidableEq G] [DecidableEq H] [DecidableEq K]
    (E:G≃*H×K) (j R S:ℕ) (a:G)
    (hH:(Finset.univ.filter (fun x:H=>x^j=(E a).1)).card≤R)
    (hK:(Finset.univ.filter (fun x:K=>x^j=(E a).2)).card≤S):
    (Finset.univ.filter (fun x:G=>x^j=a)).card≤R*S := by
  classical
  let A:=Finset.univ.filter (fun x:G=>x^j=a)
  let B:=Finset.univ.filter (fun x:H=>x^j=(E a).1)
  let C:=Finset.univ.filter (fun x:K=>x^j=(E a).2)
  have hsub:A.image E⊆B.product C:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    have hx':x^j=a:=(Finset.mem_filter.mp hx).2
    have hh: E x^j=E a:=by rw [←map_pow,hx']
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.fst hh⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd hh⟩⟩
  change A.card≤R*S
  rw [←Finset.card_image_of_injective A E.injective]
  calc
    _ ≤ (B.product C).card := Finset.card_le_card hsub
    _ = B.card*C.card := Finset.card_product B C
    _ ≤ R*S := Nat.mul_le_mul hH hK

/-- Odd prime-power carrier and a second distinct odd prime:
the number of roots of a unit is at most j squared. -/
theorem odd_two_prime_power_fiber_budget (p l e j:ℕ)
    [NeZero (p^e)] [NeZero l] [NeZero (p^e*l)]
    (hp:p.Prime) (hl:l.Prime) (hp2:p≠2) (hl2:l≠2)
    (hne:p≠l) (he:0<e) (hj:0<j)
    (a:(ZMod (p^e*l))ˣ):
    (Finset.univ.filter (fun x:(ZMod (p^e*l))ˣ=>x^j=a)).card≤j*j := by
  have hcop:(p^e).Coprime l:=((Nat.coprime_primes hp hl).2 hne).pow_left _
  let E : (ZMod (p^e*l))ˣ ≃* (ZMod (p^e))ˣ × (ZMod l)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  apply product_power_fiber_budget E j j j a
  · exact odd_prime_power_unit_fiber_budget p e j hp hp2 he hj _
  · letI : IsCyclic (ZMod l)ˣ := by
      letI : Fact l.Prime := ⟨hl⟩
      infer_instance
    exact cyclic_power_fiber_budget j hj _
#print axioms product_power_fiber_budget
#print axioms odd_two_prime_power_fiber_budget
end Erdos287

namespace Erdos287
/-- The two complementary cyclic factors of the dyadic unit group
give a 2j bound for arbitrary power-target fibers. -/
theorem dyadic_unit_fiber_budget (e j:ℕ) [NeZero (2^e)] (hj:0<j)
    (a:(ZMod (2^e))ˣ):
    (Finset.univ.filter (fun x:(ZMod (2^e))ˣ=>x^j=a)).card≤2*j := by
  classical
  let G := (ZMod (2^e))ˣ
  let A : Subgroup G := Subgroup.zpowers ZMod.unitFive
  let B : Subgroup G := Subgroup.zpowers (-1)
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq B := Classical.decEq B
  let f : A×B →* G := {
    toFun := fun x => (x.1:G)*(x.2:G)
    map_one' := by simp
    map_mul' := by intro x y; change ((x.1:G)*(y.1:G))*((x.2:G)*(y.2:G))=((x.1:G)*(x.2:G))*((y.1:G)*(y.2:G)); ac_rfl }
  have hbij:Function.Bijective f := ZMod.isComplement'_zpowers_unitFive_neg_one e
  let E:G ≃* A×B := (MulEquiv.ofBijective f hbij).symm
  have hB: Fintype.card B≤2 := by
    rw [←Nat.card_eq_fintype_card]
    change Nat.card (Subgroup.zpowers (-1:G))≤2
    rw [Nat.card_zpowers]
    have hpow:(-1:G)^2=1:=by simp
    exact orderOf_le_of_pow_eq_one (by decide) hpow
  have hA:(Finset.univ.filter (fun x:A=>x^j=(E a).1)).card≤j := cyclic_power_fiber_budget j hj _
  have hB':(Finset.univ.filter (fun x:B=>x^j=(E a).2)).card≤2:=
    (Finset.card_filter_le _ _).trans (by simpa using hB)
  have h:=product_power_fiber_budget E j j 2 a hA hB'
  simpa [mul_comm] using h
#print axioms dyadic_unit_fiber_budget
end Erdos287

namespace Erdos287
/-- Uniform two-factor root bound including dyadic carrier layers. -/
theorem dyadic_two_prime_power_fiber_budget (l e j:ℕ)
    [NeZero (2^e)] [NeZero l] [NeZero (2^e*l)]
    (hl:l.Prime) (hl2:l≠2) (hj:0<j)
    (a:(ZMod (2^e*l))ˣ):
    (Finset.univ.filter (fun x:(ZMod (2^e*l))ˣ=>x^j=a)).card≤2*j*j := by
  have hcop:(2^e).Coprime l:=((Nat.coprime_primes Nat.prime_two hl).2 (Ne.symm hl2)).pow_left _
  let E : (ZMod (2^e*l))ˣ ≃* (ZMod (2^e))ˣ × (ZMod l)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  apply product_power_fiber_budget E j (2*j) j a
  · exact dyadic_unit_fiber_budget e j hj _
  · letI : IsCyclic (ZMod l)ˣ := ZMod.isCyclic_units_prime hl
    exact cyclic_power_fiber_budget j hj _
#print axioms dyadic_two_prime_power_fiber_budget
end Erdos287
