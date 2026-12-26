import ActualProperSweepFixture
import HighMaskMinimal
open scoped BigOperators
namespace Erdos287

/-- The verified two-layer correction yields a gap-safe actual
mask on [1,1000] whenever the full cleared mass passes the
unchanged 17 digit. This is an arithmetic correction demonstration;
it does not imply an exact sum-one representation. -/
theorem proper_sweep_gap_transfer (N:ℤ) (h17:(17:ℤ)∣N) :
    ∃ S⊆Finset.Icc 1 1000,gapSafe ((Finset.Icc 1 1000)\S) 1 1000 ∧ S.card≤7 ∧
      (11:ℤ)∣N-(∑ d∈S,Nat.lcmUpto 1000/d:ℕ) ∧
      (13:ℤ)∣N-(∑ d∈S,Nat.lcmUpto 1000/d:ℕ) ∧
      (17:ℤ)∣N-(∑ d∈S,Nat.lcmUpto 1000/d:ℕ) := by
  obtain ⟨S,hS,hcard,h11,h13,h17',hgap⟩:=actual_proper_sweep_fixture N h17
  have hsub:layer169Pool∪layer121Pool⊆Finset.Icc 2 999:=by decide +kernel
  have ht:=hS.trans hsub
  refine ⟨S,ht.trans (by intro n hn; obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩),?_,hcard,h11,h13,h17'⟩
  refine ⟨Finset.mem_sdiff.mpr ⟨by simp,?_⟩,Finset.mem_sdiff.mpr ⟨by simp,?_⟩,?_⟩
  · intro h
    have hh := Finset.mem_Icc.mp (ht h)
    omega
  · intro h
    have hh := Finset.mem_Icc.mp (ht h)
    omega
  · intro i hi hj
    by_cases hn:i∈S
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hgap i hn⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hj.le⟩,hn⟩)
#print axioms proper_sweep_gap_transfer
end Erdos287
