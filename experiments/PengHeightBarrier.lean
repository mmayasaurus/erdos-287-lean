module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287
/-- Peng's difference-divisibility condition implies distinct 2-adic
valuations. This is an intrinsic height cost of that template. -/
theorem peng_distinct_dyadic_levels (a b : Nat) (ha : 0<a) (hab : a<b)
    (hd : b-a∣a) : a.factorization 2 ≠ b.factorization 2 := by
  intro he
  have hb : 0<b := by omega
  let k := a.factorization 2
  have hpa : 2^k∣a := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr (by rfl)
  have hpb : 2^k∣b := (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr (by simpa [k] using le_of_eq he)
  obtain ⟨x,hx⟩ := hpa
  obtain ⟨y,hy⟩ := hpb
  have hn : ¬2^(k+1)∣a := by
    intro h
    have h' := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp h
    change k+1≤k at h'
    omega
  have hn' : ¬2^(k+1)∣b := by
    intro h
    have h' := (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mp h
    rw [←he] at h'
    change k+1≤k at h'
    omega
  have hxo : x%2=1 := by
    by_contra h
    have heven : 2∣x := Nat.dvd_of_mod_eq_zero (by omega)
    apply hn
    rw [hx,Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ heven
  have hyo : y%2=1 := by
    by_contra h
    have heven : 2∣y := Nat.dvd_of_mod_eq_zero (by omega)
    apply hn'
    rw [hy,Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ heven
  have hxy : x<y := by
    rw [hx,hy] at hab
    exact Nat.lt_of_mul_lt_mul_left hab
  have hdiff : 2∣y-x := Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : 2^(k+1)∣b-a := by
    rw [hx,hy,←Nat.mul_sub_left_distrib,Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ hdiff
  exact hn (dvd_trans hpow hd)

/-- If k labels lie at most H with the difference property, H must
be at least 2^(k-1). Thus improving the CRT construction alone
cannot make the template's label height polynomial in k. -/
theorem peng_height_exponential (A : Finset Nat) (H : Nat)
    (hpos : ∀ a∈A,0<a) (hmax : ∀ a∈A,a≤H)
    (hd : ∀ a∈A,∀ b∈A,a<b→b-a∣a)
    (hn : A.Nonempty) :
    2^(A.card-1)≤H := by
  classical
  have hi : Set.InjOn (fun a : Nat=>a.factorization 2) (↑A:Set Nat) := by
    intro a ha b hb he
    by_contra hn'
    rcases lt_or_gt_of_ne hn' with h|h
    · exact peng_distinct_dyadic_levels a b (hpos a ha) h (hd a ha b hb h) he
    · exact peng_distinct_dyadic_levels b a (hpos b hb) h (hd b hb a ha h) he.symm
  let S := A.image (fun a=>a.factorization 2)
  have hS : S.card=A.card := Finset.card_image_of_injOn hi
  have hne : S.Nonempty := hn.image _
  let m := S.max' hne
  have hm : m∈S := Finset.max'_mem _ _
  have hsub : S⊆Finset.range (m+1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range,hS] at hcard
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
  have hdiv : 2^m∣a := (Nat.prime_two.pow_dvd_iff_le_factorization (hpos a ha).ne').mpr (by omega)
  have hpow : 2^(A.card-1)≤(2:Nat)^m := Nat.pow_le_pow_right (by decide) (by omega)
  exact hpow.trans ((Nat.le_of_dvd (hpos a ha) hdiv).trans (hmax a ha))
#print axioms peng_distinct_dyadic_levels
#print axioms peng_height_exponential
end Erdos287

namespace Erdos287
/-- For a sparse desired adjacency graph, only actual edges force
distinct dyadic levels. Repeated levels within non-adjacent groups
are no longer disallowed. This is a proper coloring of that graph. -/
theorem peng_edge_coloring (A : Finset Nat) (E : Nat→Nat→Prop)
    (hpos : ∀ a∈A,0<a)
    (hdiv : ∀ a∈A,∀ b∈A,a<b→E a b→b-a∣a)
    (a b : Nat) (ha : a∈A) (hb : b∈A) (hab : a<b) (he : E a b) :
    a.factorization 2 ≠ b.factorization 2 :=
  peng_distinct_dyadic_levels a b (hpos a ha) hab (hdiv a ha b hb hab he)

/-- Difference divisibility on a chosen pair, not on all other
labels, is enough for Peng's adjacent multiples identity. -/
theorem peng_edge_adjacent_multiples (a b D n : Nat)
    (ha : 0<a) (hab : a<b) (had : a∣D) (hbd : b∣D)
    (hdiv : b-a∣a) :
    ∃ z c e : Nat, z=c*(D/a*n+1) ∧ z+1=e*(D/b*n+1) := by
  let d := b-a
  have hd : 0<d := by dsimp [d];omega
  have hdb : d∣b := by
    have h := Nat.dvd_add hdiv (dvd_refl d)
    have hh : a+d=b := by dsimp [d];omega
    rwa [hh] at h
  have hD : d∣D := dvd_trans hdiv had
  have h1 : d∣D*n+a := Nat.dvd_add (dvd_mul_of_dvd_left hD n) hdiv
  have h2 : d∣D*n+b := Nat.dvd_add (dvd_mul_of_dvd_left hD n) hdb
  have hA : (a/d)*(D/a*n+1)*d=D*n+a := by
    calc
      _ = (a/d*d)*(D/a*n+1) := by ac_rfl
      _ = a*(D/a*n+1) := by rw [Nat.div_mul_cancel hdiv]
      _ = D*n+a := by rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm a (D/a),Nat.div_mul_cancel had]
  have hB : (b/d)*(D/b*n+1)*d=D*n+b := by
    calc
      _ = (b/d*d)*(D/b*n+1) := by ac_rfl
      _ = b*(D/b*n+1) := by rw [Nat.div_mul_cancel hdb]
      _ = D*n+b := by rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm b (D/b),Nat.div_mul_cancel hbd]
  refine ⟨(a/d)*(D/a*n+1),a/d,b/d,rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd
  rw [Nat.add_mul,Nat.one_mul,hA,hB]
  dsimp [d];omega

#print axioms peng_edge_coloring
#print axioms peng_edge_adjacent_multiples
end Erdos287

namespace Erdos287
/-- Repeated dyadic levels are genuinely possible if only cross
edges require divisibility. The four listed labels are an exact
small witness, not yet a large sieve construction. -/
theorem peng_sparse_two_group_fixture :
    (30:Nat).factorization 2=(34:Nat).factorization 2 ∧
    (∀ a∈([30,34]:List Nat),∀ b∈([35,36]:List Nat),a<b ∧ b-a∣a) := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms peng_sparse_two_group_fixture
end Erdos287

namespace Erdos287
/-- Both independent groups can repeat levels at once, and the
four forms are still admissible via n=0 modulo each prime. -/
theorem peng_sparse_repeated_both :
    (63:Nat).factorization 2=(65:Nat).factorization 2 ∧
    (66:Nat).factorization 2=(70:Nat).factorization 2 ∧
    (∀ a∈([63,65]:List Nat),∀ b∈([66,70]:List Nat),a<b ∧ b-a∣a) ∧
    (∀ a∈([63,65,66,70]:List Nat),a∣90090) := by
  decide +kernel
#print axioms peng_sparse_repeated_both
end Erdos287
