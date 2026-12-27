import LCMMinorArcBridge
import FrequencyWitnessPruning
open scoped BigOperators
namespace Erdos287
/-- Every base with a complete preserved grid supplies a nondividing
carrier. A bounded multiplicity of base labels gives a lower bound
on the number of distinct frequency witnesses. -/
theorem base_family_witness_count (B U:Finset ℕ) (C:ℕ→Finset ℕ)
    (Q l r K:ℕ)
    (hC:∀ n∈B,(C n).Nonempty)
    (hsub:∀ n∈B,C n⊆U)
    (hb:∀ n∈B,∀ d∈C n,n∣d)
    (hwidth:∀ n∈B,r-l<n)
    (hQ:∀ n∈B,Q∣(C n).lcm id)
    (hno:∀ v,l≤v→v≤r→¬Q∣v)
    (hK:∀ d∈U,(B.filter (fun n=>d∈C n)).card≤K):
    B.card≤(U.filter (fun d=>∀ v∈Finset.Icc l r,¬d∣v)).card*K := by
  classical
  let W:=U.filter (fun d=>∀ v∈Finset.Icc l r,¬d∣v)
  have hex:∀ n∈B,∃ d∈W,d∈C n:=by
    intro n hn
    obtain ⟨d,hd,hv⟩:=lcm_family_nondividing (C n) n Q l r (by have:=hwidth n hn;omega)
      (hwidth n hn) (hC n hn) (hb n hn) (hQ n hn) hno
    exact ⟨d,Finset.mem_filter.mpr ⟨hsub n hn hd,fun v hv'=>hv v (Finset.mem_Icc.mp hv').1 (Finset.mem_Icc.mp hv').2⟩,hd⟩
  let R:=fun d=>B.filter (fun n=>d∈C n)
  have hcov:B⊆W.biUnion R:=by
    intro n hn
    obtain ⟨d,hd,hC'⟩:=hex n hn
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hn,hC'⟩⟩
  calc
    _≤(W.biUnion R).card:=Finset.card_le_card hcov
    _≤∑ d∈W,(R d).card:=Finset.card_biUnion_le
    _≤∑ _d∈W,K:=Finset.sum_le_sum (fun d hd=>hK d (Finset.mem_filter.mp hd).1)
    _=_:=by change (∑ _d∈W,K)=W.card*K; simp
#print axioms base_family_witness_count
end Erdos287

