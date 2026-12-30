import CompactTrimPolynomialGrowth
import CompactTrimFamily
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Uniform polynomial threshold for the existence of the protected
menus, with the deepest trimmed prime powers bounded polynomially. -/
theorem uniform_polynomial_trim_family :
    ∃ F A:ℕ,∀ H:ℕ,∀ I:Finset ℕ,3≤H→(∀ p∈I,p.Prime∧p≤H)→
      ∃ R:ℕ→ℕ,(∀ p∈I,p^R p≤A*(H+1)^4) ∧
        ∀ B≥F*(H+1)^15,5∣B→Nonempty (TrimFamily B I R) := by
  obtain ⟨C,D,hD⟩:=polynomial_trim_depth_selection
  let A:=2*C+5123000
  let E:=2*D+1280000*(A+1)^2+3000
  refine ⟨1000+9*A+E*A,A,?_⟩
  intro H I hH hI
  let L:=2*I.card+1
  let T:=2*(C+160000*(L+1)^2+2*max H 8+1000)+3
  let R:=fun p:ℕ=>Nat.log p T+2
  let M:=I.sup (fun q=>q^R q)
  let Z:=∑ q∈I,q^R q
  let L':=2*Z+1
  let T':=2*(D+160000*(L'+1)^2+2*max H 8+1000)+3
  let Bmin:=1000+M*((H+8)*H*H)+T'*(H*M)
  have hg:=polynomial_trim_growth C D H I hH hI
  change T≤A*(H+1)^2 ∧ M≤A*(H+1)^4 ∧ Z≤A*(H+1)^5 ∧
      T'≤E*(H+1)^10 ∧ Bmin≤(1000+9*A+E*A)*(H+1)^15 at hg
  refine ⟨R,fun p hp=>(Finset.le_sup (f:=fun q=>q^R q) hp).trans hg.2.1,?_⟩
  intro B hB h5
  have hmin:Bmin≤B:=hg.2.2.2.2.trans hB
  have hh:=hD H I hH hI B hmin h5
  classical
  let menu:ℕ→ℕ→Finset ℕ:=fun p j=>if h':p∈I∧0<j∧j≤Nat.log p B-R p then Classical.choose (hh p h'.1 j h'.2.1 h'.2.2) else ∅
  refine ⟨⟨menu,?_⟩⟩
  intro p hp j hj hj'
  simp only [menu,dif_pos (show p∈I∧0<j∧j≤Nat.log p B-R p from ⟨hp,hj,hj'⟩)]
  exact Classical.choose_spec (hh p hp j hj hj')
#print axioms uniform_polynomial_trim_family
end Erdos287.FreeLayerLift
