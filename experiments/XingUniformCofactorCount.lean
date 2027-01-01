import XingCofactorPlacement
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- For a product B in a given positive band, a sufficiently broad target
interval guarantees at least K odd squarefree q-free cofactors. -/
theorem xing_uniform_cofactor_count (X Z B L K q:ℕ)
    (hB:0<B) (hX:0<X) (hXZ:X≤Z) (hq:q.Prime) (hq3:3≤q)
    (hL:Z<B*L)
    (hwidth: B*(2*(K+L.sqrt+2)*60+4)≤Z-X) :
    ∃ C:Finset ℕ,K≤C.card ∧ ∀ d∈C,0<d∧d<L∧Odd d∧Squarefree d∧¬q∣d∧
      X≤B*d∧B*d≤Z := by
  classical
  let u:ℕ:=(X+B-1)/B
  let v:ℕ:=Z/B
  let C:Finset ℕ:=(Finset.Icc u v).filter fun n=>Odd n∧Squarefree n∧¬q∣n
  obtain ⟨hu,hplace,hwidth'⟩:=xing_cofactor_placement X Z B hB hX hXZ
  change 0<u at hu
  change (∀ d∈Finset.Icc u v,X≤B*d∧B*d≤Z) at hplace
  change Z-X≤B*(v-u+2) at hwidth'
  have hvL:v<L:=by
    dsimp [v]
    exact (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [mul_comm] using hL)
  have hwidth'' : 2*(K+L.sqrt+2)*60+4≤v-u+2:=
    Nat.le_of_mul_le_mul_left (hwidth.trans hwidth') hB
  have huv:u≤v:=by omega
  have hcount:=xing_odd_squarefree_interval u v q hu huv hq hq3
  change ((13:ℝ)/60)*((v-u)/2:ℕ)≤(C.card:ℝ)+v.sqrt+2 at hcount
  have hh : 60*(K+L.sqrt+2)≤(v-u)/2:=by omega
  have hhR : (60:ℝ)*(K+(L.sqrt:ℝ)+2)≤(((v-u)/2:ℕ):ℝ):=by exact_mod_cast hh
  have hsqNat:v.sqrt≤L.sqrt:=Nat.sqrt_le_sqrt hvL.le
  have hsq:(v.sqrt:ℝ)≤L.sqrt:=by exact_mod_cast hsqNat
  have h1:(K:ℝ)≤C.card:=by nlinarith
  refine ⟨C,by exact_mod_cast h1,?_⟩
  intro d hd
  obtain ⟨hi,hod,hs,hqf⟩:=Finset.mem_filter.mp hd
  obtain ⟨hl,hr⟩:=Finset.mem_Icc.mp hi
  exact ⟨hu.trans_le hl,hr.trans_lt hvL,hod,hs,hqf,hplace d hi⟩

#print axioms xing_uniform_cofactor_count
end Erdos287
