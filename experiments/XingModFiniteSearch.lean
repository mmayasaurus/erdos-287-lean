import XingModPropagationMonotoneStrength
open scoped BigOperators
namespace Erdos287
open Classical

/-- Replace the unbounded existential by the finite triple menu:
prime base at most M, maximal exponent at most log_2 M, and
cofactor cap at most J. This is a finite equivalence. -/
theorem xing_mod_reject_finite (P U:Finset ℕ) (Y M J:ℕ):
    xingModCanReject P U Y M J ↔
    ∃ w∈((Nat.primesLE M)×ˢ(Finset.Icc 1 (Nat.log 2 M)))×ˢ(Finset.Icc 1 J),
      let p:=w.1.1
      let e:=w.1.2
      let K:=w.2
      Y<p^e∧p^e≤M∧M/p^e≤K∧K<p∧
      let I:=Finset.Icc 1 (M/p^e)
      let F:=I.filter fun j=>p^e*j∈P
      let V:=I.filter fun j=>p^e*j∈U
      let D:=Nat.lcmUpto K
      (p-(∑ j∈F,D/j)%p)%p∉xingTopModDP p (fun j=>D/j) ((V\F).sort (·≤·)) := by
  constructor
  · rintro ⟨p,e,K,hp,he,hy,hm,hK,hKJ,hj,hjp,hbad⟩
    have hpM:p≤M:=by
      have h:=Nat.pow_le_pow_right hp.pos (show 1≤e by omega)
      exact (by simpa using h.trans hm)
    have heL:e≤Nat.log 2 M:=Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans hm)
    refine ⟨((p,e),K),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpM,hp⟩,Finset.mem_Icc.mpr ⟨he,heL⟩⟩,Finset.mem_Icc.mpr ⟨hK,hKJ⟩⟩,hy,hm,hj,hjp,hbad⟩
  · rintro ⟨⟨⟨p,e⟩,K⟩,hw,hy,hm,hj,hjp,hbad⟩
    obtain ⟨hpe,hk⟩:=Finset.mem_product.mp hw
    obtain ⟨hp,he⟩:=Finset.mem_product.mp hpe
    exact ⟨p,e,K,(Nat.mem_primesLE.mp hp).2,(Finset.mem_Icc.mp he).1,hy,hm,(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2,hj,hjp,hbad⟩

#print axioms xing_mod_reject_finite
end Erdos287
