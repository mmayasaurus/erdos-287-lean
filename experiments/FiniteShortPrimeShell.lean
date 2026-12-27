import OverlappingPrimePhaseMass
open scoped BigOperators
namespace Erdos287
/-- Explicit finite shell bound with prime-occurrence hypotheses.
For h = ceil(M^theta) and a density-zero exceptional set, these
numerical hypotheses eventually hold. That analytic step is not
asserted here. -/
theorem finite_short_prime_shell (a M h:ℕ) (ys:List ℕ)
    (hx:Counterexample (a::ys)) (hm:(a::ys).getLast (by simp)=M)
    (hM:64≤M) (hh:16*(h+1)≤M)
    (E:Finset ℕ) (hE:64*E.card≤M)
    (hbad:∀ u, M/4≤u→u≤M→
      (∀ p,u≤p→p≤u+h→¬p.Prime)→u∈E):
    (∑ i∈Finset.Ico a M,(1:ℚ)/(i+1))+1/(32*((h:ℚ)+1))≤2 := by
  classical
  let T:=Finset.Icc (M/4+2) (3*M/8)
  let P:ℕ→Prop:=fun u=>∃ q,q.Prime∧u≤q∧q≤u+h
  let Q:ℕ→Prop:=fun u=>∃ p,p.Prime∧2*u+1≤p∧p≤2*u+1+h
  have hspan:=counterexample_endpoint_bounds a M ys hx hm
  have hT:∀ t∈T,M<4*t ∧ 2*t+2*h+1≤M ∧ a<2*t:=by
    intro t ht
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp ht
    omega
  have hp:∀ t∈T,¬P t→t∈E:=by
    intro t ht hn
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp ht
    apply hbad _ (by omega) (by omega)
    intro p hp1 hp2 hp3
    exact hn ⟨p,hp3,hp1,hp2⟩
  have hq:∀ t∈T,¬Q t→2*t+1∈E:=by
    intro t ht hn
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp ht
    apply hbad _ (by omega) (by omega)
    intro p hp1 hp2 hp3
    exact hn ⟨p,hp3,hp1,hp2⟩
  have H:=overlapping_prime_phase_mass a M h ys hx hm (by omega) T E E hT P Q hp hq
    (fun t _ ht=>ht) (by intro t ht hn; obtain ⟨p,hp,hp1,hp2⟩:=hn; exact ⟨p,hp,hp1,by omega⟩)
  have hcard:16*T.card≥M:=by
    dsimp [T]
    rw [Nat.card_Icc]
    omega
  have hbound:M≤32*(T.card-2*E.card):=by omega
  have hq' : (M:ℚ)≤32*((T.card:ℚ)-E.card-E.card):=by
    have h1 : (M:ℚ)≤16*(T.card:ℚ):=by exact_mod_cast hcard
    have h2 : 64*(E.card:ℚ)≤M:=by exact_mod_cast hE
    linarith
  have hMq:(0:ℚ)<M:=by exact_mod_cast (show 0<M by omega)
  have hhq:0<(h:ℚ)+1:=by positivity
  push_cast at H
  have hle:1/(32*((h:ℚ)+1))≤((T.card:ℚ)-E.card-E.card)/(((h:ℚ)+1)*M):=by
    apply (div_le_div_iff₀ (by positivity) (mul_pos hhq hMq)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hq' hhq.le]
  linarith
#print axioms finite_short_prime_shell
end Erdos287

