import TwoLayerProperFixture
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- A full two-step actual correction, not just a modular toy:
process 13² and then 11² on the universal LCM(1000), deleting
only from the specified proper-power layers. The second step
preserves the corrected 13 digit, and no two selected deletion
sites are adjacent. -/
theorem actual_proper_sweep_fixture (N:ℤ) (h17:(17:ℤ)∣N) :
    ∃ S⊆layer169Pool∪layer121Pool,S.card≤7 ∧
      (11:ℤ)∣N-(∑ d∈S,Nat.lcmUpto 1000/d:ℕ) ∧
      (13:ℤ)∣N-(∑ d∈S,Nat.lcmUpto 1000/d:ℕ) ∧
      (17:ℤ)∣N-(∑ d∈S,Nat.lcmUpto 1000/d:ℕ) ∧
      ∀ d∈S,d+1∉S := by
  classical
  -- The 13² row has only 5 sites; verify its full residue menu directly.
  have h13cover : ∀ r<13,∃ S∈layer169Pool.powerset,(∑ d∈S,((Nat.lcmUpto 1000/d)%13))%13=r := by
    intro r hr
    interval_cases r <;> decide +kernel
  let r:ℕ:=(N%13).toNat
  have hr0:0≤N%13:=Int.emod_nonneg _ (by decide)
  have hr:r<13:=by
    have hh:=Int.emod_lt_of_pos N (by decide : (0:ℤ)<13)
    exact_mod_cast (show (r:ℤ)<13 by dsimp [r]; rwa [Int.toNat_of_nonneg hr0])
  obtain ⟨T,hT,ht⟩:=h13cover r hr
  have hTsub:=Finset.mem_powerset.mp hT
  have ht' : (∑ d∈T,Nat.lcmUpto 1000/d)%13=r := by
    have he : ((∑ d∈T,Nat.lcmUpto 1000/d:ℕ):ZMod 13)=
        ((∑ d∈T,(Nat.lcmUpto 1000/d)%13:ℕ):ZMod 13) := by
      rw [Nat.cast_sum,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _).symm
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    change (∑ d∈T,Nat.lcmUpto 1000/d)%13=(∑ d∈T,(Nat.lcmUpto 1000/d)%13)%13 at hm
    exact hm.trans ht
  let N':ℤ:=N-(∑ d∈T,Nat.lcmUpto 1000/d:ℕ)
  have h13':(13:ℤ)∣N' := by
    dsimp [N']
    apply Int.modEq_iff_dvd.mp
    symm
    change N%13=((∑ d∈T,Nat.lcmUpto 1000/d:ℕ):ℤ)%13
    have hcast : ((∑ d∈T,Nat.lcmUpto 1000/d:ℕ):ℤ)%(13:ℤ)=(r:ℤ) := by exact_mod_cast ht'
    rw [hcast]
    exact (Int.toNat_of_nonneg hr0).symm
  have h17':(17:ℤ)∣N' := by
    apply dvd_sub h17
    exact_mod_cast (Finset.dvd_sum (fun d hd=> show 17∣Nat.lcmUpto 1000/d from by
      have hh:=hTsub hd
      simp [layer169Pool] at hh
      obtain ⟨c,hc,rfl⟩:=hh
      obtain ⟨hlo,hhi⟩:=hc
      interval_cases c <;> decide +kernel) : 17∣∑ d∈T,Nat.lcmUpto 1000/d)
  obtain ⟨U,hU,hUc,h11,h13f,h17f⟩:=upper_121_fixture ∅ (by simp) N' h13' h17'
  let V:=U.image (fun c=>121*c)
  have hV:V⊆layer121Pool:=Finset.image_subset_image (hU.trans Finset.sdiff_subset)
  have hd:Disjoint T V := Finset.disjoint_left.mpr (fun d hd hv=>(no_contact_121_169 d (hV hv) d (hTsub hd)).1 rfl)
  have hsumV : ∑ d∈V,Nat.lcmUpto 1000/d=∑ c∈U,Nat.lcmUpto 1000/(121*c) := by
    apply Finset.sum_image
    intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<121) he
  refine ⟨T∪V,Finset.union_subset (hTsub.trans Finset.subset_union_left) (hV.trans Finset.subset_union_right),?_,?_,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd]
    have h1:T.card≤layer169Pool.card:=Finset.card_le_card hTsub
    have h2:V.card≤U.card:=Finset.card_image_le
    have h3:layer169Pool.card=5:=by decide
    omega
  · rw [Finset.sum_union hd,hsumV,Nat.cast_add,←sub_sub]; exact h11
  · rw [Finset.sum_union hd,hsumV,Nat.cast_add,←sub_sub]; exact h13f
  · rw [Finset.sum_union hd,hsumV,Nat.cast_add,←sub_sub]; exact h17f
  · intro d hd' hn
    rcases Finset.mem_union.mp hd' with ht|hv <;> rcases Finset.mem_union.mp hn with ht'|hv'
    · have hh:∀ n∈layer169Pool,169∣n:=by decide +kernel
      have h1:=hh d (hTsub ht)
      have h2:=hh (d+1) (hTsub ht')
      have hh := (Nat.dvd_add_iff_right h1).mpr h2
      have hle:=Nat.le_of_dvd (by decide : 0<1) hh
      omega
    · exact (no_contact_121_169 (d+1) (hV hv') d (hTsub ht)).2.2 rfl
    · exact (no_contact_121_169 d (hV hv) (d+1) (hTsub ht')).2.1 rfl
    · have hh:∀ n∈layer121Pool,121∣n:=by decide +kernel
      have h1:=hh d (hV hv)
      have h2:=hh (d+1) (hV hv')
      have hh := (Nat.dvd_add_iff_right h1).mpr h2
      have hle:=Nat.le_of_dvd (by decide : 0<1) hh
      omega
#print axioms actual_proper_sweep_fixture
end Erdos287
