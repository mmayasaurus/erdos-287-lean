import ActualContactScoreBudget
import OneSidedPrimeContact
open scoped BigOperators
namespace Erdos287

/-- Each of cofactors 3 and 6 is separately permitted in row 11,
but no passing row mask contains both. -/
def row11Menu : Finset ℕ := Finset.Icc 2 6

theorem row11_contact_score :
    ∀ S∈row11Menu.powerset, (∑ c∈S,(c:ZMod 11)⁻¹)=0 →
      (S.filter (fun c=>c=3 ∨ c=6)).card≤1 := by decide +kernel

theorem row11_independent_contacts :
    ({2,3,4,5}:Finset ℕ)⊆row11Menu ∧
    (∑ c∈({2,3,4,5}:Finset ℕ),(c:ZMod 11)⁻¹)=0 ∧
    ({2,4,6}:Finset ℕ)⊆row11Menu ∧
    (∑ c∈({2,4,6}:Finset ℕ),(c:ZMod 11)⁻¹)=0 := by decide +kernel

/-- Two separate contacts in the same arithmetic row force both 33
and 66, contradicting its exact maximum contact degree. Neither
contact alone excludes that row. -/
theorem contact_degree_17_70 (A:Finset ℕ)
    (hA:A⊆Finset.Icc 17 70) (hg:gapSafe A 17 70)
    (hp:(∑ n∈A,Nat.lcmUpto 70/n)%11=0)
    (hq:(∑ n∈A,Nat.lcmUpto 70/n)%17=0)
    (hr:(∑ n∈A,Nat.lcmUpto 70/n)%13=0) : False := by
  have hA':∀ n∈A,17≤n ∧ n≤70:=fun n hn=>Finset.mem_Icc.mp (hA hn)
  have hA'':∀ n∈A,0<n ∧ n≤70:=fun n hn=>⟨by have :=(hA' n hn).1;omega,(hA' n hn).2⟩
  letI:Fact (Nat.Prime 17):=⟨by decide +kernel⟩
  letI:Fact (Nat.Prime 13):=⟨by decide +kernel⟩
  letI:Fact (Nat.Prime 11):=⟨by decide +kernel⟩
  -- The 17-row has a positive small grid and no exceptions.
  have h17:ordinaryRowCofactors A 17⊆Finset.Icc 1 4:=by
    exact common_endpoint_cofactors A 17 70 17 17 17 (by decide) (by decide) (by decide) (by decide) hA'
  have hn34:34∉A:=by
    intro h
    have he:=common_pool_retained_exception A (Finset.Icc 1 4) {17} 70 17 12 (by simp)
       (by decide) (by decide) hA'' h17 (by decide) (by decide +kernel) hq
       ⟨2,(ordinary_row_image_mem A 17 2 (by decide)).mpr h⟩
    exact (show 17∉possibleBadPrimes {17} (numeratorValues (Finset.Icc 1 4) 12) by decide +kernel) he
  have h13:ordinaryRowCofactors A 13⊆Finset.Icc 2 5:=by
    exact common_endpoint_cofactors A 17 70 13 13 13 (by decide) (by decide) (by decide) (by decide) hA'
  have hn65:65∉A:=by
    intro h
    have hf:∀ S∈((Finset.Icc 2 5):Finset ℕ).powerset,(∑ c∈S,(c:ZMod 13)⁻¹)=0→5∉S:=by decide +kernel
    obtain ⟨hd,hunit⟩:=high_prime_lcm_complement 70 13 (by decide +kernel) (by decide) (by decide)
    have hunit':((Nat.lcmUpto 70/13:ℕ):ZMod 13)≠0:=fun hz=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hs:(∑ n∈A,((Nat.lcmUpto 70/n:ℕ):ZMod 13))=0:=by
      rw [←Nat.cast_sum]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hr)
    rw [ordinary_row_sum A (Nat.lcmUpto 70) 70 13 hd (by decide)
      (fun n hn=>⟨(hA'' n hn).1,(hA'' n hn).2,Finset.dvd_lcm (Finset.mem_Icc.mpr (hA'' n hn))⟩)] at hs
    have hz:=(mul_eq_zero.mp hs).resolve_left hunit'
    exact hf _ (Finset.mem_powerset.mpr h13) hz ((ordinary_row_image_mem A 13 5 (by decide)).mpr h)
  have h33:33∈A:=(hg.2.2 33 (by decide) (by decide)).resolve_right hn34
  have h66:66∈A:=(hg.2.2 65 (by decide) (by decide)).resolve_left hn65
  have h3:3∈ordinaryRowCofactors A 11:=(ordinary_row_image_mem A 11 3 (by decide)).mpr h33
  have h6:6∈ordinaryRowCofactors A 11:=(ordinary_row_image_mem A 11 6 (by decide)).mpr h66
  have h11:ordinaryRowCofactors A 11⊆row11Menu:=by
    exact common_endpoint_cofactors A 17 70 11 11 11 (by decide) (by decide) (by decide) (by decide) hA'
  obtain ⟨hd,hunit⟩:=high_prime_lcm_complement 70 11 (by decide +kernel) (by decide) (by decide)
  have hunit':((Nat.lcmUpto 70/11:ℕ):ZMod 11)≠0:=fun hz=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hs:(∑ n∈A,((Nat.lcmUpto 70/n:ℕ):ZMod 11))=0:=by
    rw [←Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hp)
  rw [ordinary_row_sum A (Nat.lcmUpto 70) 70 11 hd (by decide)
    (fun n hn=>⟨(hA'' n hn).1,(hA'' n hn).2,Finset.dvd_lcm (Finset.mem_Icc.mpr (hA'' n hn))⟩)] at hs
  have hz:= (mul_eq_zero.mp hs).resolve_left hunit'
  have hh:=row11_contact_score _ (Finset.mem_powerset.mpr h11) hz
  have hsub:({3,6}:Finset ℕ)⊆(ordinaryRowCofactors A 11).filter (fun c=>c=3 ∨ c=6):=by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl <;> simp [h3,h6]
  have hcard:=Finset.card_le_card hsub
  simp at hcard
  omega
#print axioms row11_contact_score
#print axioms row11_independent_contacts
#print axioms contact_degree_17_70
end Erdos287
