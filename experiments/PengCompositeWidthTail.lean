import PengResidueWidthDensity
namespace Erdos287
/-- Each nonzero class modulo each factor consumes only the
independent-set budget. A union bound forces many coefficients
into the common multiple of all tested moduli. -/
theorem peng_common_divisibility_width_lower (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u H r:ℕ) (Q:Finset ℕ) (hq:∀ q∈Q,0<q) (hmax:∀ a∈A,a≤H)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r):
    A.card≤(A.filter (fun a=>∀ q∈Q,q∣u+a)).card+
      ∑ q∈Q,(q-1)*min r (H/q+1) := by
  classical
  let B:=fun q=>A.filter (fun a=>¬q∣u+a)
  have hb (q:ℕ) (hq':q∈Q):(B q).card≤(q-1)*min r (H/q+1):=by
    have h:=peng_zero_residue_width_lower A E u H q r (hq q hq') hmax hdiv hsym hcap
    have he:A.card=(A.filter (fun a=>q∣u+a)).card+(B q).card:=by
      let C:=A.filter (fun a=>q∣u+a)
      have hp:C∪B q=A:=by
        ext a
        simp [C,B]
        tauto
      have hd:Disjoint C (B q):=Finset.disjoint_left.mpr (fun a ha hb=> (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
      change A.card=C.card+(B q).card
      exact hp ▸ Finset.card_union_of_disjoint hd
    omega
  let U:=Q.biUnion B
  let T:=A.filter (fun a=>∀ q∈Q,q∣u+a)
  have hpart:U∪T=A:=by
    ext a
    simp only [U,T,B,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter]
    constructor
    · rintro (⟨q,hq,ha,hn⟩|⟨ha,_⟩) <;> exact ha
    · intro ha
      by_cases hh:∀ q∈Q,q∣u+a
      · exact Or.inr ⟨ha,hh⟩
      · push_neg at hh
        obtain ⟨q,hq,hn⟩:=hh
        exact Or.inl ⟨q,hq,ha,hn⟩
  have hud:U.card≤∑ q∈Q,(q-1)*min r (H/q+1):=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum hb)
  have hh:=Finset.card_union_le U T
  rw [hpart] at hh
  change A.card≤T.card+∑ q∈Q,(q-1)*min r (H/q+1)
  omega
#print axioms peng_common_divisibility_width_lower
end Erdos287
