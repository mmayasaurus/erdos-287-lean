import GrowingPoleBudget
open scoped BigOperators
open Classical
namespace Erdos287
def highPoleSite (B n:ℕ):Prop :=
  ∃ q e:ℕ,q.Prime∧0<e∧B<q^e∧q^e∣n

/-- A prime row with cofactors below the original threshold does
not meet that high support, even if its entire row must vanish. -/
theorem row_below_high_support (B p j:ℕ) (hp:p.Prime)
    (hj:0<j) (hjp:j<p) (hB:p≤B) : ¬highPoleSite B (p*j) := by
  rintro ⟨q,e,hq,he,hbig,hd⟩
  by_cases hqp:q=p
  · subst q
    have hnot:¬p∣j:=fun h=>not_lt_of_ge (Nat.le_of_dvd hj h) hjp
    have hz:=Nat.factorization_eq_zero_of_not_dvd hnot
    have hval: e≤(p*j).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hp.ne_zero hj.ne')).mp hd
    rw [Nat.factorization_mul hp.ne_zero hj.ne',Finsupp.add_apply,hp.factorization_self,hz,add_zero] at hval
    have h1:e=1:=by omega
    simp [h1] at hbig
    omega
  · have hn:¬q∣p:= by
      intro h
      exact hqp (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one)
    have hc:=hq.coprime_pow_of_not_dvd (m:=e) hn
    have hdj:q^e∣j:=hc.symm.dvd_of_dvd_mul_left hd
    have hle:=Nat.le_of_dvd hj hdj
    omega

/-- Different sufficiently large prime rows cannot identify a
site when each cofactor is smaller than either prime. -/
theorem small_cofactor_row_disjoint (p q i j:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hj:0<j) (hjp:j<p) (h:p*i=q*j):p=q:=by
  have hd:p∣q*j:=h ▸ dvd_mul_right p i
  rcases hp.dvd_mul.mp hd with hdq|hdj
  · exact ((Nat.dvd_prime hq).mp hdq).resolve_left hp.ne_one
  · exact False.elim (not_lt_of_ge (Nat.le_of_dvd hj hdj) hjp)

/-- A disjoint family of odd-prime rows below the high-stage
threshold forces additional omissions of BOTH parities. The
specified cofactor sets give a count, not just one witness. -/
theorem terminal_mixed_parity_count (S P J:Finset ℕ) (a M B K m:ℕ)
    (hP:∀ p∈P,p.Prime∧p≤B∧K<p∧M/p≤m∧poleBudget m<p)
    (hJ:∀ j∈J,0<j∧∀ p∈P,j<p∧a≤p*j∧p*j≤M∧p%2=1)
    (hS:∀ n∈S,0<n∧n≤M) (hg:(gridMass S).den∣K) (hK:0<K)
    (b:ℕ) :
    P.card*(J.filter (fun j=>j%2=b)).card ≤
      ((Finset.Icc a M).filter (fun n=>n∉S∧¬highPoleSite B n∧n%2=b)).card := by
  classical
  let F:=P.product (J.filter (fun j=>j%2=b))
  let f:ℕ×ℕ→ℕ:=fun z=>z.1*z.2
  have hf:F.image f⊆(Finset.Icc a M).filter (fun n=>n∉S∧¬highPoleSite B n∧n%2=b):=by
    intro n hn
    obtain ⟨⟨p,j⟩,hz,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hp,hj⟩:=Finset.mem_product.mp hz
    obtain ⟨hj,hb⟩:=Finset.mem_filter.mp hj
    obtain ⟨hpp,hpB,hpK,hpm,hpb⟩:=hP p hp
    have hj0:0<j:=(hJ j hj).1
    obtain ⟨hjp,hlo,hhi,hpar⟩:=(hJ j hj).2 p hp
    have hnot:¬p∣K:=fun h=>not_lt_of_ge (Nat.le_of_dvd hK h) hpK
    have hmiss:p*j∉S:=fun h=>actual_prime_pole_target S M p m K hpp hnot hpm hpb hS hg _ h (dvd_mul_right p j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,
      hmiss,row_below_high_support B p j hpp hj0 hjp hpB,by rw [Nat.mul_mod,hpar,one_mul,Nat.mod_mod,hb]⟩
  have hinj:Set.InjOn f ↑F:=by
    rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
    obtain ⟨hp,hi⟩:=Finset.mem_product.mp hi
    obtain ⟨hq,hj⟩:=Finset.mem_product.mp hj
    have hjJ: j∈J:=(Finset.mem_filter.mp hj).1
    have hpq:=small_cofactor_row_disjoint p q i j (hP p hp).1 (hP q hq).1
      (hJ j hjJ).1 ((hJ j hjJ).2 p hp).1 he
    subst q
    have he' : p*i=p*j:=he
    have hij:=Nat.eq_of_mul_eq_mul_left (hP p hp).1.pos he'
    subst j
    rfl
  have hc:=Finset.card_le_card hf
  rw [Finset.card_image_of_injOn hinj] at hc
  dsimp [F] at hc
  rw [Finset.card_product] at hc
  exact hc
#print axioms row_below_high_support
#print axioms small_cofactor_row_disjoint
#print axioms terminal_mixed_parity_count
end Erdos287

namespace Erdos287
/-- Three actual medium prime rows force six extra even omissions
and three extra odd omissions beyond the original high-pole sites. -/
theorem terminal_mixed_parity_fixture (S:Finset ℕ)
    (hS:∀ n∈S,0<n∧n≤1000) (hg:(gridMass S).den∣10):
    6≤((Finset.Icc 400 1000).filter (fun n=>n∉S∧¬highPoleSite 250 n∧n%2=0)).card ∧
    3≤((Finset.Icc 400 1000).filter (fun n=>n∉S∧¬highPoleSite 250 n∧n%2=1)).card:=by
  classical
  let P:Finset ℕ:={211,223,227}
  let J:Finset ℕ:={2,3,4}
  have hp:∀ p∈P,p.Prime∧p≤250∧10<p∧1000/p≤4∧poleBudget 4<p:=by
    intro p hp
    simp [P] at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  have hj:∀ j∈J,0<j∧∀ p∈P,j<p∧400≤p*j∧p*j≤1000∧p%2=1:=by
    intro j hj
    simp [J] at hj
    rcases hj with rfl|rfl|rfl <;> decide +kernel
  have h0:=terminal_mixed_parity_count S P J 400 1000 250 10 4 hp hj hS hg (by decide) 0
  have h1:=terminal_mixed_parity_count S P J 400 1000 250 10 4 hp hj hS hg (by decide) 1
  have hc0:P.card*(J.filter (fun j=>j%2=0)).card=6:=by decide +kernel
  have hc1:P.card*(J.filter (fun j=>j%2=1)).card=3:=by decide +kernel
  rw [hc0] at h0
  rw [hc1] at h1
  exact ⟨h0,h1⟩
#print axioms terminal_mixed_parity_fixture
end Erdos287
