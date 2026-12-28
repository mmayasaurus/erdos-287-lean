import ProtectedColumnDensity
import PrimeDyadicReciprocalMass
open Filter Asymptotics
open scoped Topology
namespace Erdos287

/-- Prime columns in (W,2W] with the row prime removed. At most one
prime is lost; 2 is automatically absent for W≥2. -/
def protectedHalfColumns (p W:ℕ):Finset ℕ:=(halfPrimePool (2*W)).erase p

theorem protected_half_columns_geometry (p W:ℕ) (hW:2≤W):
    ∀ q∈protectedHalfColumns p W,q.Prime ∧ q≠2 ∧ q≠p ∧ W<q ∧ q≤2*W := by
  intro q hq
  obtain ⟨hne,hq⟩:=Finset.mem_erase.mp hq
  obtain ⟨hq1,hq2⟩:=Finset.mem_sdiff.mp hq
  obtain ⟨hhi,hpr⟩:=Nat.mem_primesLE.mp hq1
  have hlo:W<q:=by
    by_contra! h
    apply hq2
    exact Nat.mem_primesLE.mpr ⟨by omega,hpr⟩
  exact ⟨hpr,by omega,hne,hlo,hhi⟩

theorem eventual_protected_half_columns_count:
    ∀ᶠ W:ℕ in atTop,∀ p:ℕ,
      (W:ℝ)/(5*Real.log (2*(W:ℝ)))≤((protectedHalfColumns p W).card:ℝ) := by
  have ht:Tendsto (fun W:ℕ=>2*W) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with W hW
    omega
  have hlog:∀ᶠ W:ℕ in atTop,1≤(W:ℝ)/(5*Real.log (2*(W:ℝ))) := by
    have hh:=isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1 by norm_num)
    have hbase:(fun x:ℝ=>Real.log x)=o[atTop](fun x:ℝ=>x):=by simpa using hh
    have hsmall:=hbase.bound (show (0:ℝ)<1/20 by norm_num)
    have htop:Tendsto (fun W:ℕ=>2*(W:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    filter_upwards [htop.eventually hsmall,eventually_ge_atTop (2:ℕ)] with W hn hW
    have hW':(2:ℝ)≤W:=by exact_mod_cast hW
    have hp:0<Real.log (2*(W:ℝ)):=Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (show (0:ℝ)≤2*W by positivity)] at hn
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  filter_upwards [ht.eventually eventually_prime_half_interval_log_count,hlog,eventually_ge_atTop (2:ℕ)] with W hcount hlarge hW
  intro p
  have hcard:(1/5:ℝ)*((2*W:ℕ)/Real.log (2*W:ℕ))≤((halfPrimePool (2*W)).card:ℝ):=by
    rw [halfPrimePool_card,Nat.cast_sub]
    · exact hcount
    · exact Nat.monotone_primeCounting (Nat.div_le_self _ _)
  have hErase:(halfPrimePool (2*W)).card≤(protectedHalfColumns p W).card+1:=by
    unfold protectedHalfColumns
    by_cases hp:p∈halfPrimePool (2*W)
    · rw [Finset.card_erase_of_mem hp];omega
    · simp [Finset.erase_eq_of_notMem hp]
  have hEraseR:((halfPrimePool (2*W)).card:ℝ)≤((protectedHalfColumns p W).card:ℝ)+1:=by exact_mod_cast hErase
  have hlog0:0<Real.log (2*(W:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*W by omega))
  push_cast at hcard
  have he:(1/5:ℝ)*(2*(W:ℝ)/Real.log (2*(W:ℝ)))=2*((W:ℝ)/(5*Real.log (2*(W:ℝ)))):=by ring
  rw [he] at hcard
  linarith

#print axioms protected_half_columns_geometry
#print axioms eventual_protected_half_columns_count
end Erdos287

namespace Erdos287
set_option maxRecDepth 10000
/-- Give the common multiplier actual small-prime columns from a
dyadic interval, rather than a hypothetical finite pool. -/
theorem eventual_actual_prime_column_supply
    (R L a C Cphys:ℕ) (hR:2≤R) (hC:0<C) (hphys:0<Cphys) :
    ∃ ρ:ℚ,0<ρ ∧ ∃ D:ℕ,0<D ∧
    ∀ (M p e U V K W:ℕ→ℕ), Tendsto M atTop atTop → Tendsto V atTop atTop → Tendsto W atTop atTop →
    (∀ n,(p n).Prime ∧ p n≠2 ∧ 0<e n) →
    (∀ n,0<W n) →
    (∀ n,M n≤Cphys*(p n^e n*W n)*(V n-U n+1)) →
    (∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a) →
    (∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V n-U n+1) →
    (∀ᶠ n in atTop,0<U n ∧ U n<V n ∧ V n≤C*(V n-U n)) →
    ∀ᶠ n in atTop,∃ Y:ℕ,Y^R≤2^(R*(4*R*R))*V n ∧
      ∀ ε:ℕ, ε<2→∃ s:ℕ,∃ J:Finset ℕ,
        U n≤s∧s≤V n∧s%2=ε∧s.Coprime (p n)∧boundedPrimePowers s Y∧
        (W n:ℝ)/(10*Real.log (2*(W n:ℝ)))≤(J.card:ℝ) ∧
        ∀ q∈J,q.Prime∧q≠2∧q≠p n∧W n<q∧q≤2*W n∧
          ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K n → 0<j → r.Prime → r^j≤M n → (σ=1∨σ= -1) →
            ((p n^e n*q:ℕ):ℤ)*s+σ ≠ m*(r:ℤ)^j := by
  classical
  obtain ⟨ρ,hρ,D,hD,h⟩:=eventual_common_protected_multiplier R L a C Cphys hR hC hphys
  refine ⟨ρ,hρ,D,hD,?_⟩
  intro M p e U V K W hM hV hWtop hp hW hscale hK hT hUV
  have hh:=h M p e U V K W hM hV hp hW hscale hK hT hUV
  filter_upwards [hh,hWtop.eventually eventual_protected_half_columns_count,hWtop.eventually (eventually_ge_atTop (2:ℕ))] with n hn hc hnW
  obtain ⟨Y,hY,hYcount⟩:=hn
  refine ⟨Y,hY,?_⟩
  intro ε hε
  let J:=protectedHalfColumns (p n) (W n)
  have hgeom:=protected_half_columns_geometry (p n) (W n) hnW
  have hcard:=hc (p n)
  have hJ:J.Nonempty:=by
    apply Finset.card_pos.mp
    have hpos:0<(W n:ℝ)/(5*Real.log (2*(W n:ℝ))):=by
      apply div_pos (by positivity)
      exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1<2*W n by omega)))
    exact_mod_cast hpos.trans_le hcard
  obtain ⟨s,hsU,hsV,hpar,hcop,hpow,hgood⟩:=hYcount J ε hJ hε (fun q hq=>by
    obtain ⟨hp,hq2,hne,hlo,hhi⟩:=hgeom q hq
    exact ⟨hp,hq2,hne,hlo.le⟩)
  let F:=@Finset.filter ℕ (fun q=>s∉properNeighborBad (p n^e n*q) (U n) (V n) (M n) (K n)∪
            ordinaryNeighborBad (p n^e n*q) (U n) (V n) (K n)) (Classical.decPred _) J
  refine ⟨s,F,hsU,hsV,hpar,hcop,hpow,?_,?_⟩
  · have hgoodR:(J.card:ℝ)/2≤(F.card:ℝ):=by
      have hh:((((J.card:ℚ)/2):ℚ):ℝ)≤((F.card:ℚ):ℝ):=Rat.cast_le.mpr hgood
      simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hh
    have hcardR:(W n:ℝ)/(5*Real.log (2*(W n:ℝ)))≤(J.card:ℝ):=hcard
    have he:(W n:ℝ)/(10*Real.log (2*(W n:ℝ)))=(W n:ℝ)/(5*Real.log (2*(W n:ℝ)))/2:=by ring
    rw [he]
    linarith
  · intro q hq
    obtain ⟨hqJ,hqBad⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hq
    obtain ⟨hq',hq2,hne,hlo,hhi⟩:=hgeom q hqJ
    have hpBad:s∉properNeighborBad (p n^e n*q) (U n) (V n) (M n) (K n):=fun h=>hqBad (Finset.mem_union_left _ h)
    have hoBad:s∉ordinaryNeighborBad (p n^e n*q) (U n) (V n) (K n):=fun h=>hqBad (Finset.mem_union_right _ h)
    exact ⟨hq',hq2,hne,hlo,hhi,no_large_prime_power_neighbor _ _ _ _ _ _ hsU hsV hoBad hpBad⟩

#print axioms eventual_actual_prime_column_supply
end Erdos287
