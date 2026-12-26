import UpperLayerCorrection
import UpperLayerPairCorrection
open scoped BigOperators
namespace Erdos287

/-- Actual proper prime-power layer (11²) in interval 1..1000:
the cofactor row 1..8 survives one arbitrary blocked site.
Every required digit is corrected by two terms, preserving
all earlier tests for 13² and 17². -/
theorem upper_121_fixture (F:Finset ℕ) (hF:F.card≤1)
    (N:ℤ) (h13:(13:ℤ)∣N) (h17:(17:ℤ)∣N) :
    ∃ S⊆(Finset.Icc 1 8)\F,S.card=2 ∧
      (11:ℤ)∣N-(∑ c∈S,Nat.lcmUpto 1000/(121*c):ℕ) ∧
      (13:ℤ)∣N-(∑ c∈S,Nat.lcmUpto 1000/(121*c):ℕ) ∧
      (17:ℤ)∣N-(∑ c∈S,Nat.lcmUpto 1000/(121*c):ℕ) := by
  letI : Fact (Nat.Prime 11):=⟨by decide⟩
  let C:=Finset.Icc 1 8
  have hC:∀ c∈C,0<c ∧ c.Coprime 11 ∧ 11^2*c≤1000 := by
    intro c hc
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hc
    interval_cases c <;> decide
  have hinj:Set.InjOn (fun c:ℕ=>(c:ZMod 11)) C := by
    intro a ha b hb he
    have h1:=Finset.mem_Icc.mp ha
    have h2:=Finset.mem_Icc.mp hb
    have h := congrArg ZMod.val he
    change (a:ZMod 11).val=(b:ZMod 11).val at h
    rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
  have hsize:11+1+2*F.card<2*C.card := by
    dsimp [C]; rw [Nat.card_Icc]; omega
  obtain ⟨S,hS,hcard,hdiv⟩:=dense_layer_pair_correction 1000 11 2 (by decide) (by decide) C F hC hinj hsize N (by change (1:ℤ)∣N; exact one_dvd N)
  have hSQ:S⊆C:=hS.trans Finset.sdiff_subset
  have hprev : ∀ q∈({13,17}:Finset ℕ),q^(Nat.log q 1000-1)∣∑ c∈S,Nat.lcmUpto 1000/(11^2*c) := by
    apply upper_layer_preserves_sum 1000 (Nat.lcmUpto 1000) 11 2 {13,17} (fun q=>Nat.log q 1000) (fun _=>1)
      (by decide) (by decide) S (Nat.lcmUpto_ne_zero 1000)
    · intro c hc
      obtain ⟨hc0,hcop,hcM⟩:=hC c (hSQ hc)
      exact ⟨hc0,hcM,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos (by decide) hc0,hcM⟩)⟩
    · intro q hq
      simp at hq
      rcases hq with rfl|rfl
      · exact ⟨by decide,by decide,Nat.factorization_lcmUpto _ (by decide),by decide⟩
      · exact ⟨by decide,by decide,Nat.factorization_lcmUpto _ (by decide),by decide⟩
  have h13' := hprev 13 (by simp)
  have h17' := hprev 17 (by simp)
  change 13∣∑ c∈S,Nat.lcmUpto 1000/(121*c) at h13'
  change 17∣∑ c∈S,Nat.lcmUpto 1000/(121*c) at h17'
  exact ⟨S,hS,hcard,hdiv,dvd_sub h13 (by exact_mod_cast h13'),dvd_sub h17 (by exact_mod_cast h17')⟩
#print axioms upper_121_fixture
end Erdos287
