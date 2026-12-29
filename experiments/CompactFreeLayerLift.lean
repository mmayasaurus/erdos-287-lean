import Mathlib.Tactic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators Pointwise
namespace Erdos287.FreeLayerLift

/-- The exact residue menu of free sites grows by at least one
per nonzero choice, even if their weights repeat. -/
theorem free_residue_card (p:ℕ) (hp:p.Prime) (S:Finset ℕ) (w:ℕ→ZMod p)
    (hn:∀ i∈S,w i≠0) :
    min p (S.card+1)≤(S.powerset.image (fun T=>∑ i∈T,w i)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hwi:=hn i (Finset.mem_insert_self _ _)
    have hS:=ih (fun j hj=>hn j (Finset.mem_insert_of_mem hj))
    let R:=S.powerset.image (fun T=>∑ i∈T,w i)
    have hR:R.Nonempty:=by
      refine ⟨0,Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩⟩
    have hsub:({0,w i}:Finset (ZMod p))+R⊆(insert i S).powerset.image (fun T=>∑ i∈T,w i):=by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hz
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hy
      have hTS:=Finset.mem_powerset.mp hT
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp only [zero_add]
        exact Finset.mem_image.mpr ⟨T,Finset.mem_powerset.mpr (hTS.trans (Finset.subset_insert _ _)),rfl⟩
      · have hx':x=w i:=by simpa using hx
        subst x
        have hiT:i∉T:=fun ht=>hi (hTS ht)
        refine Finset.mem_image.mpr ⟨insert i T,Finset.mem_powerset.mpr (Finset.insert_subset_insert _ hTS),?_⟩
        rw [Finset.sum_insert hiT]
    have hc:=ZMod.cauchy_davenport hp (s:=({0,w i}:Finset (ZMod p))) (t:=R) (by simp) hR
    have hcard:({0,w i}:Finset (ZMod p)).card=2:=by simp [hwi,Ne.symm hwi]
    rw [hcard] at hc
    have hle:=hc.trans (Finset.card_le_card hsub)
    rw [Finset.card_insert_of_notMem hi]
    change min p (S.card+1)≤R.card at hS
    omega

theorem free_residue_cover (p:ℕ) (hp:p.Prime) (S:Finset ℕ) (w:ℕ→ZMod p)
    (hn:∀ i∈S,w i≠0) (hS:p≤S.card+1) (r:ZMod p) :
    ∃ T⊆S,(∑ i∈T,w i)=r := by
  classical
  haveI : NeZero p:=⟨hp.ne_zero⟩
  let R:=S.powerset.image (fun T=>∑ i∈T,w i)
  have hc:=free_residue_card p hp S w hn
  rw [min_eq_left hS] at hc
  have hcard:R.card=Fintype.card (ZMod p):=by
    rw [ZMod.card]
    exact le_antisymm (by simpa using Finset.card_le_univ (s:=R)) hc
  have hmem:r∈R:=by rw [Finset.eq_univ_of_card _ hcard]; simp
  obtain ⟨T,hT,h⟩:=Finset.mem_image.mp hmem
  exact ⟨T,Finset.mem_powerset.mp hT,h⟩

/-- If every successive layer has at least p-1 free unit digits,
a fixed initial divisible numerator always lifts. -/
theorem free_layer_lift (p e:ℕ) (hp:p.Prime) (N:ℤ) (R:ℕ→Finset ℕ) (w:ℕ→ℤ)
    (hN:(p:ℤ)∣N)
    (hdis:∀ i<e,∀ j<e,i≠j→Disjoint (R i) (R j))
    (hcard:∀ i<e,p≤(R i).card+1)
    (hlayer:∀ i<e,∀ n∈R i,∃ u:ℤ,w n=(p:ℤ)^(i+1)*u ∧ (u:ZMod p)≠0) :
    ∃ S⊆(Finset.range e).biUnion R,(p:ℤ)^(e+1)∣N+∑ n∈S,w n := by
  classical
  induction e with
  | zero=>exact ⟨∅,Finset.empty_subset _,by simpa using hN⟩
  | succ e ih=>
    obtain ⟨S,hS,hd⟩:=ih (fun i hi j hj h=>hdis i (by omega) j (by omega) h)
      (fun i hi=>hcard i (by omega)) (fun i hi=>hlayer i (by omega))
    obtain ⟨x,hx⟩:=hd
    let u:=fun n=>w n/(p:ℤ)^(e+1)
    have hu:∀ n∈R e,w n=(p:ℤ)^(e+1)*u n ∧ (u n:ZMod p)≠0:=by
      intro n hn
      obtain ⟨v,hv,hv0⟩:=hlayer e (by omega) n hn
      have hpow:(p:ℤ)^(e+1)≠0:=pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have he:u n=v:=by dsimp [u];rw [hv,Int.mul_ediv_cancel_left _ hpow]
      rw [he]
      exact ⟨hv,hv0⟩
    obtain ⟨T,hT,hres⟩:=free_residue_cover p hp (R e) (fun n=>(u n:ZMod p))
      (fun n hn=>(hu n hn).2) (hcard e (by omega)) (-(x:ZMod p))
    have hST:Disjoint S T:=by
      rw [Finset.disjoint_left]
      intro n hn ht
      obtain ⟨i,hi,hir⟩:=Finset.mem_biUnion.mp (hS hn)
      have hlt:=Finset.mem_range.mp hi
      exact Finset.disjoint_left.mp (hdis i (by omega) e (by omega) (by omega)) hir (hT ht)
    refine ⟨S∪T,?_,?_⟩
    · intro n hn
      rcases Finset.mem_union.mp hn with h|h
      · obtain ⟨k,hk,hr⟩:=Finset.mem_biUnion.mp (hS h)
        exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by have :=Finset.mem_range.mp hk;omega),hr⟩
      · exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_range.mpr (by omega),hT h⟩
    · rw [Finset.sum_union hST,←add_assoc,hx]
      have hsum:∑ n∈T,w n=(p:ℤ)^(e+1)*∑ n∈T,u n:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        exact (hu n (hT hn)).1
      rw [hsum,←mul_add,pow_succ]
      apply mul_dvd_mul_left
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hres]
      abel

#print axioms free_residue_cover
#print axioms free_layer_lift
theorem valuation_weight (D d p i:ℕ) (hp:p.Prime) (hD:0<D)
    (hd:0<d) (hdiv:d∣D) (hval:(D/d).factorization p=i) :
    ∃ u:ℤ,((D/d:ℕ):ℤ)=(p:ℤ)^i*u ∧ (u:ZMod p)≠0 := by
  have hpos:0<D/d:=Nat.div_pos (Nat.le_of_dvd hD hdiv) hd
  have hpow:p^i∣D/d:=(hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
  obtain ⟨k,hk⟩:=hpow
  refine ⟨k,by exact_mod_cast hk,?_⟩
  intro h
  have hkp:p∣k:=(ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
  have hh:p^(i+1)∣D/d:=by
    rw [hk,pow_succ]
    exact mul_dvd_mul_left _ hkp
  have hv: i+1≤(D/d).factorization p:=(hp.pow_dvd_iff_le_factorization hpos.ne').mp hh
  omega

theorem actual_free_layers (D p e:ℕ) (hp:p.Prime) (hD:0<D)
    (hv:D.factorization p=e+1)
    (R:ℕ→Finset ℕ) (N:ℤ)
    (hN:(p:ℤ)∣N)
    (hcard:∀ i<e,p≤(R i).card+1)
    (hR:∀ i<e,∀ d∈R i,0<d∧d∣D∧d.factorization p=e-i) :
    ∃ S⊆(Finset.range e).biUnion R,(p:ℤ)^(e+1)∣N+∑ d∈S,((D/d:ℕ):ℤ) := by
  apply free_layer_lift p e hp N R _ hN
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro d hd he
    have h1: d.factorization p=e-i:=(hR i hi d hd).2.2
    have h2: d.factorization p=e-j:=(hR j hj d he).2.2
    omega
  · exact hcard
  · intro i hi d hd
    obtain ⟨hd0,hdiv,hval⟩:=hR i hi d hd
    apply valuation_weight D d p (i+1) hp hD hd0 hdiv
    rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv,hval]
    omega

#print axioms valuation_weight
#print axioms actual_free_layers
end Erdos287.FreeLayerLift
