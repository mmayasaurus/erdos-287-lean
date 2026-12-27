import NeutralTripleOrder
open scoped BigOperators
namespace Erdos287
def tripleOrderA:Finset ℕ:=Finset.Icc 2 31\{4,12,6,30}
def tripleOrderB:Finset ℕ:=Finset.Icc 2 31\{3,5}
def tripleOrderLabel (n:ℕ):Bool:=n=5 || n=6 || n=30
def tripleOrderRank (b:Bool):ℕ:=if b then 5 else 3

theorem triple_order_bounds :
    gapSafe tripleOrderA 2 31∧gapSafe tripleOrderB 2 31:=by
  constructor <;> refine ⟨by decide +kernel,by decide +kernel,?_⟩ <;>
  intro n hn hm <;> interval_cases n <;> decide +kernel

/-- Choosing the later exchange on its own removes 5 while
leaving 4 missing. The earlier exchange first is gap safe. -/
theorem triple_order_dependency_fixture:
    blockEdge tripleOrderA tripleOrderB tripleOrderLabel true false ∧
    ¬gapSafe (mixedMask tripleOrderA tripleOrderB (mixedBlockSites tripleOrderA tripleOrderB tripleOrderLabel {true})) 2 31:=by
  have he:blockEdge tripleOrderA tripleOrderB tripleOrderLabel true false:=by
    exact ⟨5,by decide +kernel,4,by decide +kernel,Or.inr (by decide),by decide +kernel,by decide +kernel⟩
  refine ⟨he,?_⟩
  intro h
  have hc:EdgeClosed (blockEdge tripleOrderA tripleOrderB tripleOrderLabel) {true}:=
    (mixed_block_gap_iff tripleOrderA tripleOrderB 2 31 tripleOrderLabel {true}
      triple_order_bounds.1 triple_order_bounds.2 (by decide +kernel) (by decide +kernel)).mp h
  have hh:=hc true false (by decide) he
  exact (by decide : false∉({true}:Finset Bool)) hh

theorem triple_order_good_first:
    gapSafe (mixedMask tripleOrderA tripleOrderB (mixedBlockSites tripleOrderA tripleOrderB tripleOrderLabel {false})) 2 31 ∧
    gridMass (mixedMask tripleOrderA tripleOrderB (mixedBlockSites tripleOrderA tripleOrderB tripleOrderLabel {false}))=gridMass tripleOrderA:=by
  have h:=oriented_neutral_threshold tripleOrderA tripleOrderB 2 31 tripleOrderLabel tripleOrderRank Finset.univ 3
    triple_order_bounds.1 triple_order_bounds.2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp) (by decide +kernel)
  have hc:(Finset.univ:Finset Bool).filter (fun b=>tripleOrderRank b≤3)={false}:=by decide +kernel
  simpa only [hc] using h
#print axioms triple_order_bounds
#print axioms triple_order_dependency_fixture
#print axioms triple_order_good_first
end Erdos287
