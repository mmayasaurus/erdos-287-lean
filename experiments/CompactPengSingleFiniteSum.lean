import CompactPengSingleStateMoment
import CompactPengMarkedFullTupleSum
namespace Erdos287.CompactPole
noncomputable section
open Set
local instance (p:Prop):Decidable p:=Classical.propDecidable p
set_option maxHeartbeats 1000000

def compactSingleTupleWeight (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (d:(Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)):ℂ:=
  (compactJointRealCoefficient n u h δ N d.1:ℂ)*(compactJointRealCoefficient n u h δ N d.2:ℂ)/
    ∏ j,((Nat.lcm (d.1 j) (d.2 j)).totient:ℂ)

theorem compact_single_decoration_sum (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (W:ℕ) (i:Fin (n+2)) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0):
    (∑' p:PrimeDecoration (n+2) W,if (assemble p).1 i=1 ∧ (assemble p).2 i=1 then compactSingleTupleWeight n u h δ N (assemble p) else 0)=
      ∑ d∈(compactTupleBox (n+2) ⌈N⌉₊).filter (fun d=>compactTupleAllowed W d ∧ d.1 i=1 ∧ d.2 i=1),compactSingleTupleWeight n u h δ N d:=by
  classical
  let T:Finset ((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)):=(compactTupleBox (n+2) ⌈N⌉₊).filter (fun d=>compactTupleAllowed W d ∧ d.1 i=1 ∧ d.2 i=1)
  have hf:((assemble (k:=n+2) (W:=W)) ⁻¹' (T:Set ((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)))).Finite:=T.finite_toSet.preimage assemble_injective.injOn
  let S:=hf.toFinset
  have hS(p:PrimeDecoration (n+2) W):p∈S↔assemble p∈T:=hf.mem_toFinset
  have hs0 (p:PrimeDecoration (n+2) W)(hp:p∉S):(if (assemble p).1 i=1 ∧ (assemble p).2 i=1 then compactSingleTupleWeight n u h δ N (assemble p) else 0)=0:=by
    split_ifs with hmark
    swap
    · rfl
    have hT:assemble p∉T:=fun ht=>hp ((hS p).mpr ht)
    have hB:assemble p∉compactTupleBox (n+2) ⌈N⌉₊:=fun hb=>hT (Finset.mem_filter.mpr ⟨hb,compact_assemble_allowed p,hmark⟩)
    rw [compact_mem_tuple_box] at hB
    push_neg at hB
    unfold compactSingleTupleWeight
    by_cases hL:∀ i,(assemble p).1 i<⌈N⌉₊
    · obtain ⟨i,hi⟩:=hB hL
      rw [compact_joint_coefficient_supported n u h δ N hh hcap hN he (assemble p).2 i ((Nat.le_ceil N).trans (by exact_mod_cast hi))]
      simp
    · push_neg at hL
      obtain ⟨i,hi⟩:=hL
      rw [compact_joint_coefficient_supported n u h δ N hh hcap hN he (assemble p).1 i ((Nat.le_ceil N).trans (by exact_mod_cast hi))]
      simp
  rw [tsum_eq_sum (s:=S) hs0]
  have hkeep:(∑ p∈S,if (assemble p).1 i=1 ∧ (assemble p).2 i=1 then compactSingleTupleWeight n u h δ N (assemble p) else 0)=
      ∑ p∈S,compactSingleTupleWeight n u h δ N (assemble p):=by
    apply Finset.sum_congr rfl
    intro p hp
    rw [if_pos (Finset.mem_filter.mp ((hS p).mp hp)).2.2]
  rw [hkeep]
  have hImage:S.image assemble=T:=by
    ext d
    constructor
    · intro hd;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hd;exact (hS p).mp hp
    · intro hd
      obtain ⟨p,hp⟩:=compact_assemble_surjective d (Finset.mem_filter.mp hd).2.1
      exact Finset.mem_image.mpr ⟨p,(hS p).mpr (hp.symm ▸ hd),hp⟩
  change (∑ p∈S,compactSingleTupleWeight n u h δ N (assemble p))=∑ d∈T,compactSingleTupleWeight n u h δ N d
  rw [←hImage,Finset.sum_image (fun _ _ _ _ h=>assemble_injective h)]

#print axioms compact_single_decoration_sum
end
end Erdos287.CompactPole
