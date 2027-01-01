import PengEdgePeriodHeight
namespace Erdos287
/-- A compatible collection of many edges whose product of
gap lengths greatly overcounts their actual simultaneous period. -/
def pengDemoEdges:Finset (ℕ×ℕ):=
  (((Finset.Icc 1 32:Finset ℕ)×ˢ(Finset.Icc 1 32:Finset ℕ)).filter
    (fun e=>e.1<e.2∧(e.1+e.2)%3=0∧(e.2-e.1)∣159+e.1))
def pengDemoGap (e:ℕ×ℕ):ℕ:=e.2-e.1
theorem peng_demo_edge_count:pengDemoEdges.card=50:=by
  unfold pengDemoEdges
  decide +kernel
theorem peng_demo_lcm:pengDemoEdges.lcm pengDemoGap=845404560:=by
  unfold pengDemoEdges pengDemoGap
  decide +kernel
theorem peng_demo_product: (∏ e∈pengDemoEdges,pengDemoGap e) > 10^29 := by
  unfold pengDemoEdges pengDemoGap
  decide +kernel
theorem peng_demo_compatible:∀ e∈pengDemoEdges,pengDemoGap e∣159+e.1:=by
  intro e he
  exact (Finset.mem_filter.mp he).2.2.2
#print axioms peng_demo_edge_count
#print axioms peng_demo_lcm
#print axioms peng_demo_product
#print axioms peng_demo_compatible
end Erdos287
