import HighMaskGlobalOmission
import HighMaskMaximal
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Existence of any passing gap-safe mask upgrades to existence
of an almost-full passing gap-safe mask (conditional on the same
initial high congruence), by cardinality maximalization. -/
theorem eventual_sparse_high_mask_lift (R:ℕ) (hR:0<R):
    ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)∧
        R*(Finset.Icc a M\A).card≤M := by
  filter_upwards [eventual_global_high_mask_omission R hR] with n hn
  intro M B a hM ha hB hBsq hBlo hlog hsep hex
  let P:=fun A:Finset ℕ=>compactGapSafe A a M∧(Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
  obtain ⟨A,hA,hprop,hmax⟩:=exists_card_max_mask (U:=Finset.Icc a M) (P:=P) hex
  exact ⟨A,hA,hprop.1,hprop.2,hn M B a hM ha hB hBsq hBlo hlog hsep A hA hprop.1 hprop.2 (fun S hS hg hp=>hmax S hS ⟨hg,hp⟩)⟩
#print axioms eventual_sparse_high_mask_lift
end Erdos287
