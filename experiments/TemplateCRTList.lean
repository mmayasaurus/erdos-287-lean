module
public import TemplateCollisionCRT
@[expose] public section
namespace Erdos287
/-- A finite system of congruences is represented by a balanced
CRT tree. The leaves have the prescribed residue and modulus.
Existential correctness allows the enormous final shift to
stay symbolic; only compatibility at the nodes is required. -/
def crtListSatisfies (xs : List (Nat × Nat)) (t : Nat) : Prop :=
  ∀ e∈xs,t≡e.1 [MOD e.2]

theorem crtList_nil : crtListSatisfies [] 0 := by simp [crtListSatisfies]
theorem crtList_append (A B : List (Nat × Nat)) (x : Nat)
    (ha : crtListSatisfies A x) (hb : crtListSatisfies B x) :
    crtListSatisfies (A++B) x := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact ha e h
  · exact hb e h

/-- Check children by their moduli and known residues. The
parent stores only a single residue and its lcm. -/
theorem crtList_lift (A : List (Nat × Nat)) (r m t : Nat)
    (hs : crtListSatisfies A r) (hm : ∀ e∈A,e.2∣m)
    (ht : t≡r [MOD m]) :
    crtListSatisfies A t := by
  intro e he
  exact (ht.of_dvd (hm e he)).trans (hs e he)

theorem crtList_join (A B : List (Nat × Nat)) (r m s n t : Nat)
    (ha : crtListSatisfies A r) (hb : crtListSatisfies B s)
    (hma : ∀ e∈A,e.2∣m) (hmb : ∀ e∈B,e.2∣n)
    (htr : t≡r [MOD m]) (hts : t≡s [MOD n]) :
    crtListSatisfies (A++B) t :=
  crtList_append A B t (crtList_lift A r m t ha hma htr)
    (crtList_lift B s n t hb hmb hts)

/-- A symbolic merge using only the common-gcd condition. -/
theorem crtList_join_exists (A B : List (Nat × Nat)) (r m s n : Nat)
    (ha : crtListSatisfies A r) (hb : crtListSatisfies B s)
    (hma : ∀ e∈A,e.2∣m) (hmb : ∀ e∈B,e.2∣n)
    (hm : 0<m) (hn : 0<n) (h : r≡s [MOD Nat.gcd m n]) :
    ∃ t<Nat.lcm m n,crtListSatisfies (A++B) t := by
  obtain ⟨t,ht,hr,hs⟩:=template_compatible_shift_exists r s m n hm hn h
  exact ⟨t,ht,crtList_join A B r m s n t ha hb hma hmb hr hs⟩

/-- Product of all moduli gives a universal common multiple. -/
def crtListModulus (A : List (Nat × Nat)) : Nat := (A.map Prod.snd).prod
theorem crtList_modulus_dvd (A : List (Nat × Nat)) (e : Nat × Nat) (he : e∈A) :
    e.2∣crtListModulus A := by
  exact List.dvd_prod (List.mem_map.mpr ⟨e,he,rfl⟩)

#print axioms crtList_join
#print axioms crtList_join_exists
#print axioms crtList_modulus_dvd
end Erdos287

namespace Erdos287
theorem gcd_lcm_distr (a b c : Nat) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    Nat.gcd a (Nat.lcm b c)=Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  have hL := Nat.lcm_ne_zero hb hc
  have h1 : Nat.gcd a b≠0 := by simp [Nat.gcd_eq_zero_iff,ha]
  have h2 : Nat.gcd a c≠0 := by simp [Nat.gcd_eq_zero_iff,ha]
  have h3 : Nat.gcd a (Nat.lcm b c)≠0 := by simp [Nat.gcd_eq_zero_iff,ha]
  apply Nat.eq_of_factorization_eq' h3 (Nat.lcm_ne_zero h1 h2)
  rw [Nat.factorization_gcd ha hL,Nat.factorization_lcm hb hc,
      Nat.factorization_lcm h1 h2,Nat.factorization_gcd ha hb,Nat.factorization_gcd ha hc]
  ext p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply]
  exact inf_sup_left _ _ _

/-- Combine the lcm of all moduli, not their product. This is
what permits compatible repeated prime factors. -/
def crtListLcm (A : List (Nat × Nat)) : Nat :=
  A.foldr (fun e m=>Nat.lcm e.2 m) 1

theorem crtList_lcm_pos (A : List (Nat × Nat))
    (hpos : ∀ e∈A,0<e.2) : 0<crtListLcm A := by
  induction A with
  | nil => decide
  | cons e A ih =>
    change 0<Nat.lcm e.2 (crtListLcm A)
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hpos e (by simp)).ne'
      (ih (fun d hd=>hpos d (by simp [hd]))).ne')

theorem crtList_lcm_dvd (A : List (Nat × Nat)) (e : Nat × Nat) (he : e∈A) :
    e.2∣crtListLcm A := by
  induction A with
  | nil => simp at he
  | cons d A ih =>
    change e.2∣Nat.lcm d.2 (crtListLcm A)
    rcases List.mem_cons.mp he with h|h
    · rw [h];exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

/-- If each residue agrees with r modulo its gcd with m,
then every simultaneous solution agrees with r modulo the gcd
of the whole lcm. -/
theorem crtList_compatible_lcm (A : List (Nat × Nat)) (r m t : Nat)
    (hs : crtListSatisfies A t) (hm : 0<m) (hpos : ∀ e∈A,0<e.2)
    (hc : ∀ e∈A,r≡e.1 [MOD Nat.gcd m e.2]) :
    r≡t [MOD Nat.gcd m (crtListLcm A)] := by
  induction A with
  | nil => simp [crtListLcm,Nat.ModEq,Nat.mod_one]
  | cons e A ih =>
    change r≡t [MOD Nat.gcd m (Nat.lcm e.2 (crtListLcm A))]
    rw [gcd_lcm_distr m e.2 (crtListLcm A) hm.ne' (hpos e (by simp)).ne'
      (crtList_lcm_pos A (fun d hd=>hpos d (by simp [hd]))).ne',←Nat.modEq_and_modEq_iff_modEq_lcm]
    refine ⟨?_,ih (fun d hd=>hs d (by simp [hd])) (fun d hd=>hpos d (by simp [hd]))
        (fun d hd=>hc d (by simp [hd]))⟩
    exact (hc e (by simp)).trans
      ((hs e (by simp)).of_dvd (Nat.gcd_dvd_right m e.2)).symm

/-- Generalized CRT for a pairwise compatible list. The
solution is bounded by the lcm of the moduli. -/
theorem crtList_exists (A : List (Nat × Nat))
    (hpos : ∀ e∈A,0<e.2)
    (hc : A.Pairwise (fun a b=>a.1≡b.1 [MOD Nat.gcd a.2 b.2])) :
    ∃ t<crtListLcm A,crtListSatisfies A t := by
  induction A with
  | nil => exact ⟨0,by decide,crtList_nil⟩
  | cons e A ih =>
    obtain ⟨he,hA⟩:=List.pairwise_cons.mp hc
    have hposA : ∀ d∈A,0<d.2 := fun d hd=>hpos d (by simp [hd])
    obtain ⟨t,ht,hs⟩:=ih hposA hA
    have hh := crtList_compatible_lcm A e.1 e.2 t hs (hpos e (by simp)) hposA he
    obtain ⟨u,hu,hr,hs'⟩:=template_compatible_shift_exists e.1 t e.2
      (crtListLcm A) (hpos e (by simp)) (crtList_lcm_pos A hposA) hh
    refine ⟨u,hu,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with heq|heq
    · simpa [heq] using hr
    · exact (hs'.of_dvd (crtList_lcm_dvd A d heq)).trans (hs d heq)

#print axioms crtList_compatible_lcm
#print axioms crtList_exists
end Erdos287

namespace Erdos287
/-- A more economical overlap certificate: remove a common
factor K from each modulus, leaving residuals that are pairwise
coprime and coprime to all the other moduli. If the gcd of any
two original moduli divides K, a shared residue modulo the
individual gcds with K ensures all pairwise compatibility. -/
theorem crtList_shared_gcd (A : List (Nat × Nat)) (r K : Nat)
    (h1 : ∀ e∈A,r≡e.1 [MOD Nat.gcd e.2 K])
    (h2 : A.Pairwise (fun a b=>Nat.gcd a.2 b.2∣K)) :
    A.Pairwise (fun a b=>a.1≡b.1 [MOD Nat.gcd a.2 b.2]) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨ha,hA⟩:=List.pairwise_cons.mp h2
    refine List.pairwise_cons.mpr ⟨?_,ih (fun e he=>h1 e (by simp [he])) hA⟩
    intro b hb
    have hda := Nat.dvd_gcd (Nat.gcd_dvd_left a.2 b.2) (ha b hb)
    have hdb := Nat.dvd_gcd (Nat.gcd_dvd_right a.2 b.2) (ha b hb)
    exact ((h1 a (by simp)).of_dvd hda).symm.trans
      ((h1 b (by simp [hb])).of_dvd hdb)

theorem crtList_shared_exists (A : List (Nat × Nat)) (r K : Nat)
    (hpos : ∀ a∈A,0<a.2)
    (h1 : ∀ e∈A,r≡e.1 [MOD Nat.gcd e.2 K])
    (h2 : A.Pairwise (fun a b=>Nat.gcd a.2 b.2∣K)) :
    ∃ t<crtListLcm A,crtListSatisfies A t :=
  crtList_exists A hpos (crtList_shared_gcd A r K h1 h2)

#print axioms crtList_shared_gcd
#print axioms crtList_shared_exists
end Erdos287

namespace Erdos287
theorem crt_residual_pair (d e K : Nat) (hd : 0<d) (he : 0<e) (hK : 0<K)
    (h : Nat.Coprime (d/Nat.gcd d K) (e/Nat.gcd e K)) :
    Nat.gcd d e∣K := by
  have hgd := Nat.gcd_dvd_left d K
  have hge := Nat.gcd_dvd_left e K
  have hgK1 : Nat.gcd d K ≠0 := by simp [Nat.gcd_eq_zero_iff,hd.ne']
  have hgK2 : Nat.gcd e K ≠0 := by simp [Nat.gcd_eq_zero_iff,he.ne']
  have hrd : d/Nat.gcd d K≠0 := by
    intro hn
    have hh := Nat.div_mul_cancel hgd
    rw [hn,zero_mul] at hh
    omega
  have hre : e/Nat.gcd e K≠0 := by
    intro hn
    have hh := Nat.div_mul_cancel hge
    rw [hn,zero_mul] at hh
    omega
  have hfactd := Nat.factorization_mul hrd hgK1
  rw [Nat.div_mul_cancel hgd,Nat.factorization_gcd hd.ne' hK.ne'] at hfactd
  have hfacte := Nat.factorization_mul hre hgK2
  rw [Nat.div_mul_cancel hge,Nat.factorization_gcd he.ne' hK.ne'] at hfacte
  have hg : Nat.gcd d e≠0 := by simp [Nat.gcd_eq_zero_iff,hd.ne']
  apply (Nat.factorization_le_iff_dvd hg hK.ne').mp
  rw [Nat.factorization_gcd hd.ne' he.ne']
  intro p
  have hd' := congrArg (fun f : Nat →₀ Nat=>f p) hfactd
  have he' := congrArg (fun f : Nat →₀ Nat=>f p) hfacte
  have hc : (d/Nat.gcd d K).factorization p ⊓ (e/Nat.gcd e K).factorization p=0 := by
    have hh := Nat.factorization_gcd hrd hre
    rw [h.gcd_eq_one] at hh
    have hh' := congrArg (fun f : Nat →₀ Nat=>f p) hh
    simpa using hh'.symm
  simp only [add_apply,Finsupp.inf_apply] at hd' he'
  change min (d.factorization p) (e.factorization p)≤K.factorization p
  change min _ _=0 at hc
  omega
#print axioms crt_residual_pair
end Erdos287

namespace Erdos287
/-- Build the residue system directly from the offset list. -/
def offsetConstraints : List Nat → List (Nat × Nat)
  | [] => []
  | a::A => A.map (fun b=>((b-a)-a%(b-a),b-a)) ++ offsetConstraints A

theorem offset_constraint_mem (Z : List Nat) (h : Z.Pairwise (· < ·))
    (t : Nat) (hs : crtListSatisfies (offsetConstraints Z) t) :
    Z.Pairwise (fun a b=>a<b ∧ b-a∣t+a) := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    obtain ⟨ha,hZ⟩:=List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hZ (fun e he=>hs e (List.mem_append.mpr (Or.inr he)))⟩
    intro b hb
    refine ⟨ha b hb,?_⟩
    let d := b-a
    have hmem : (d-a%d,d)∈offsetConstraints (a::Z) :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b,hb,rfl⟩))
    have ht := hs _ hmem
    have hd : 0<d := by dsimp [d];have :=ha b hb;omega
    have ha' : a%d<d := Nat.mod_lt _ hd
    have hmod : (d-a%d + a)%d=0 := by
      rw [Nat.add_mod]
      have he : d-a%d + a%d=d := Nat.sub_add_cancel (Nat.le_of_lt ha')
      by_cases h0 : a%d=0
      · simp [h0]
      · have hb' : d-a%d<d := by omega
        rw [Nat.mod_eq_of_lt hb',he,Nat.mod_self]
    apply Nat.dvd_of_mod_eq_zero
    have hta := ht.add_right a
    change (t+a)%d=(d-a%d+a)%d at hta
    exact hta.trans hmod
#print axioms offset_constraint_mem
end Erdos287

namespace Erdos287
def crtResiduals (K : Nat) (A : List (Nat × Nat)) : List Nat :=
  A.map (fun a=>a.2/Nat.gcd a.2 K)

theorem crt_coprime_append (A B : List Nat)
    (ha : A.Pairwise Nat.Coprime) (hb : B.Pairwise Nat.Coprime)
    (hc : Nat.Coprime A.prod B.prod) :
    (A++B).Pairwise Nat.Coprime := by
  rw [List.pairwise_append]
  refine ⟨ha,hb,?_⟩
  intro a hA b hB
  exact (hc.coprime_dvd_left (List.dvd_prod hA)).coprime_dvd_right (List.dvd_prod hB)

theorem crt_residuals_pairwise (K : Nat) (A : List (Nat × Nat))
    (hK : 0<K) (hpos : ∀ a∈A,0<a.2)
    (h : (crtResiduals K A).Pairwise Nat.Coprime) :
    A.Pairwise (fun a b=>Nat.gcd a.2 b.2∣K) := by
  unfold crtResiduals at h
  rw [List.pairwise_map] at h
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨ha,hA⟩:=List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih (fun e he=>hpos e (by simp [he])) hA⟩
    intro b hb
    exact crt_residual_pair a.2 b.2 K (hpos a (by simp)) (hpos b (by simp [hb])) hK (ha b hb)

#print axioms crt_coprime_append
#print axioms crt_residuals_pairwise
end Erdos287

namespace Erdos287
/-- Balanced product certificate soundness. Instead of
recomputing giant products at every leaf or checking 1.9M
pairs, explicitly certify a binary product tree, with one gcd
per internal node. -/
inductive CoprimeTree : List Nat → Nat → Prop
  | leaf (a : Nat) : CoprimeTree [a] a
  | node {A B : List Nat} {a b : Nat} :
      CoprimeTree A a → CoprimeTree B b → Nat.Coprime a b →
      CoprimeTree (A++B) (a*b)

theorem coprimeTree_sound {A : List Nat} {n : Nat}
    (h : CoprimeTree A n) : A.Pairwise Nat.Coprime ∧ A.prod=n := by
  induction h with
  | leaf a => simp
  | node hA hB hcop ihA ihB =>
    refine ⟨crt_coprime_append _ _ ihA.1 ihB.1 ?_,?_⟩
    · rw [ihA.2,ihB.2];exact hcop
    · rw [List.prod_append,ihA.2,ihB.2]
#print axioms coprimeTree_sound
end Erdos287

namespace Erdos287
def coprimeTreeCheck (fuel : Nat) (A : List Nat) : Nat × Bool :=
  match fuel with
  | 0 => (A.prod, A.length≤1)
  | k+1 =>
    if A.length≤1 then (A.prod,true)
    else
      let L := coprimeTreeCheck k (A.take (A.length/2))
      let R := coprimeTreeCheck k (A.drop (A.length/2))
      (L.1*R.1,L.2 && R.2 && decide (Nat.Coprime L.1 R.1))

theorem coprimeTreeCheck_sound (fuel : Nat) (A : List Nat) :
    (coprimeTreeCheck fuel A).1=A.prod ∧
      ((coprimeTreeCheck fuel A).2=true→A.Pairwise Nat.Coprime) := by
  have small : ∀ A : List Nat,A.length≤1→A.Pairwise Nat.Coprime := by
    intro A h
    cases A with
    | nil => simp
    | cons a A =>
      cases A with
      | nil => simp
      | cons b B => simp at h
  induction fuel generalizing A with
  | zero =>
    simp [coprimeTreeCheck]
    exact small A
  | succ k ih =>
    unfold coprimeTreeCheck
    split
    · rename_i h
      exact ⟨rfl,fun _=>small A h⟩
    · rename_i h
      let L := A.take (A.length/2)
      let R := A.drop (A.length/2)
      have hL:=ih L
      have hR:=ih R
      have he : L++R=A := List.take_append_drop _ _
      constructor
      · change (coprimeTreeCheck k L).1*(coprimeTreeCheck k R).1=A.prod
        rw [hL.1,hR.1,←List.prod_append,he]
      · intro hb
        change ((coprimeTreeCheck k L).2 && (coprimeTreeCheck k R).2 &&
          decide (Nat.Coprime (coprimeTreeCheck k L).1 (coprimeTreeCheck k R).1))=true at hb
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
        rw [←he]
        apply crt_coprime_append L R (hL.2 hb.1.1) (hR.2 hb.1.2)
        simpa [hL.1,hR.1] using hb.2

#print axioms coprimeTreeCheck_sound
end Erdos287
