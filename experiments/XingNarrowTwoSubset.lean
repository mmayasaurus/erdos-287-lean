import XingNarrowSinglePair
namespace Erdos287
open scoped BigOperators
/-- In a narrow interval, reciprocal mass is injective on sets
with at most two denominators, including across cardinalities. -/
theorem xing_narrow_two_subset (A B:Finset ℕ) (L W:ℕ)
    (hL:0<L) (hs:2*W^2<L)
    (hA:∀ a∈A,L≤a∧a≤L+W) (hB:∀ a∈B,L≤a∧a≤L+W)
    (hAc:A.card≤2) (hBc:B.card≤2)
    (he:(∑ a∈A,(1:ℚ)/a)=∑ b∈B,(1:ℚ)/b):A=B := by
  classical
  have hW:W<L:=by nlinarith [Nat.le_mul_self W]
  have cases2 (S:Finset ℕ) (h:S.card≤2):
      S=∅∨(∃ a,S={a})∨(∃ a b,a≠b∧S={a,b}):=by
    by_cases hz:S.card=0
    · exact Or.inl (Finset.card_eq_zero.mp hz)
    by_cases ho:S.card=1
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp ho))
    · have hh:S.card=2:=by omega
      obtain ⟨a,b,hab,hS⟩:=Finset.card_eq_two.mp hh
      exact Or.inr (Or.inr ⟨a,b,hab,hS⟩)
  have hp (S:Finset ℕ) (h:S.Nonempty) (hS:∀ a∈S,L≤a∧a≤L+W):
      0<∑ a∈S,(1:ℚ)/a:=Finset.sum_pos (fun a ha=>by
        have hh:0<a:=hL.trans_le (hS a ha).1
        positivity) h
  rcases cases2 A hAc with hA0|⟨a,rfl⟩|⟨a,b,hab,rfl⟩
  · subst A
    by_contra hn
    have h:=hp B (Finset.nonempty_iff_ne_empty.mpr (Ne.symm hn)) hB
    simp only [Finset.sum_empty] at he
    linarith
  · have ha:=hA a (by simp)
    rcases cases2 B hBc with hB0|⟨c,rfl⟩|⟨c,d,hcd,rfl⟩
    · subst B
      have h:=hp ({a}:Finset ℕ) (by simp) hA
      simp at he h
      linarith
    · have hc:=hB c (by simp)
      have ha0:(0:ℚ)<a:=by exact_mod_cast (show 0<a by omega)
      have hc0:(0:ℚ)<c:=by exact_mod_cast (show 0<c by omega)
      simp only [Finset.sum_singleton] at he
      field_simp at he
      have hac:a=c:=by exact_mod_cast he.symm
      rw [hac]
    · have hc:=hB c (by simp)
      have hd:=hB d (by simp)
      rw [Finset.sum_singleton,Finset.sum_insert (by simpa using hcd),Finset.sum_singleton] at he
      exact (ne_of_lt (xing_narrow_single_pair L W a c d hL hW ha hc hd) he).elim
  · have ha:=hA a (by simp)
    have hb:=hA b (by simp)
    rcases cases2 B hBc with hB0|⟨c,rfl⟩|⟨c,d,hcd,rfl⟩
    · subst B
      have h:=hp ({a,b}:Finset ℕ) (by simp) hA
      simp only [Finset.sum_empty] at he
      linarith
    · have hc:=hB c (by simp)
      rw [Finset.sum_insert (by simpa using hab),Finset.sum_singleton,Finset.sum_singleton] at he
      exact (ne_of_lt (xing_narrow_single_pair L W c a b hL hW hc ha hb) he.symm).elim
    · have hc:=hB c (by simp)
      have hd:=hB d (by simp)
      rw [Finset.sum_insert (by simpa using hab),Finset.sum_insert (by simpa using hcd),Finset.sum_singleton,Finset.sum_singleton] at he
      rcases xing_narrow_pair_rigid L W a b c d hL ha hb hc hd hs he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact Finset.pair_comm _ _
#print axioms xing_narrow_two_subset
end Erdos287
