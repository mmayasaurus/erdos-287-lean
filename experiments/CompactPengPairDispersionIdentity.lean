import CompactPengPairSourceUpper
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- A finite divisor coefficient representation of the upper sieve, with
all signs permitted. The error is the actual signed discrepancy, not
an assumed relative error of an abstract product. -/
def compactPairRootMass {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (q:ℕ):ℝ :=
  ∑ r∈Ioc L R,if q∣A j*r+1 then compactPairSourceWeight A W i lam r else 0

def compactPairD1 {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (c:ℕ→₀ℝ) (density:ℕ→ℝ):ℝ :=
  ∑ q∈c.support,c q*(compactPairRootMass A W L R i j lam q-
    compactOrdinaryPrimeCount A W L R i lam*density q)

def compactPairMain (c:ℕ→₀ℝ) (density:ℕ→ℝ):ℝ :=
  ∑ q∈c.support,c q*density q

def compactDivisorUpper (c:ℕ→₀ℝ) (m:ℕ):ℝ :=
  ∑ q∈c.support,if q∣m then c q else 0

theorem compact_two_stage_identity {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (lam:(Fin k→ℕ)→₀ℝ) (c:ℕ→₀ℝ) (density:ℕ→ℝ):
    (∑ r∈Ioc L R,compactPairSourceWeight A W i lam r*compactDivisorUpper c (A j*r+1))=
      compactOrdinaryPrimeCount A W L R i lam*compactPairMain c density+
        compactPairD1 A W L R i j lam c density:=by
  classical
  unfold compactDivisorUpper compactPairMain compactPairD1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  unfold compactPairRootMass
  have heq:(∑ r∈Ioc L R,compactPairSourceWeight A W i lam r*
    (if q∣A j*r+1 then c q else 0))=c q*(∑ r∈Ioc L R,if q∣A j*r+1 then compactPairSourceWeight A W i lam r else 0):=by
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> ring
  rw [heq]
  ring

theorem compact_pair_count_of_dispersion {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ) (i j:Fin k)
    (z lam:(Fin k→ℕ)→₀ℝ) (c:ℕ→₀ℝ) (density:ℕ→ℝ) (Zref:ℝ)
    (hmajor:compactOrdinaryPairCount A W L R i j z≤
      ∑ r∈Ioc L R,compactPairSourceWeight A W i lam r*compactDivisorUpper c (A j*r+1))
    (hmain:compactOrdinaryPrimeCount A W L R i lam*compactPairMain c density≤
      (2/(10767/20000)+3/10000:ℝ)*Zref)
    (hdisp:|compactPairD1 A W L R i j lam c density|≤(1/100000:ℝ)*Zref):
    compactOrdinaryPairCount A W L R i j z≤(2/(10767/20000)+3/10000+1/100000:ℝ)*Zref:=by
  rw [compact_two_stage_identity A W L R i j lam c density] at hmajor
  have H:compactPairD1 A W L R i j lam c density≤(1/100000:ℝ)*Zref:=(le_abs_self _).trans hdisp
  linarith only [hmajor,hmain,H]
#print axioms compact_two_stage_identity
#print axioms compact_pair_count_of_dispersion
end
end Erdos287.CompactPole
