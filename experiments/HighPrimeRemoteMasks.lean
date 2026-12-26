import HighPrimeRemoteGeometry
open scoped BigOperators
/-- The matched high-prime remote switches have injective signed changes
at any baseline, since the raw changes are distinct even up to sign. -/
theorem matching_signed_injective {G : Type*} [AddCommGroup G]
    (M : Finset (ℕ×ℕ)) (v : ℕ→G)
    (h : ∀ a∈M,∀ b∈M,a≠b →
      v a.2-v a.1≠v b.2-v b.1 ∧ v a.2-v a.1≠ -(v b.2-v b.1))
    (x : ↥M→Bool) :
    Function.Injective (signedWeight (fun i : ↥M=>v i.val.2-v i.val.1) x) := by
  intro a b he
  apply Subtype.ext
  by_contra hn
  have hh := h a.val a.property b.val b.property hn
  cases ha:x a <;> cases hb:x b <;> simp [signedWeight,ha,hb] at he
  · apply hh.1
    calc
      v a.val.2-v a.val.1 = -(v a.val.1-v a.val.2) := by abel
      _ = -(v b.val.1-v b.val.2) := congrArg Neg.neg he
      _ = v b.val.2-v b.val.1 := by abel
  · apply hh.2
    calc
      v a.val.2-v a.val.1 = -(v a.val.1-v a.val.2) := by abel
      _ = -(v b.val.2-v b.val.1) := congrArg Neg.neg he
  · exact hh.2 (by simpa [neg_sub] using he)
  · exact hh.1 he
#print axioms matching_signed_injective

/-- The remote matching can be fed directly into the packed-mask theorem:
if removal and addition cofactors have distinct inverse values, the
raw signed weights are nonzero and injective under arbitrary baseline choices. -/
theorem matched_row_packed {p : ℕ} [NeZero p] (hp : p.Prime)
    (M : Finset (ℕ×ℕ)) (v : ℕ→ZMod p)
    (hnz : ∀ a∈M,v a.2≠v a.1)
    (h : ∀ a∈M,∀ b∈M,a≠b →
      v a.2-v a.1≠v b.2-v b.1 ∧ v a.2-v a.1≠ -(v b.2-v b.1))
    (x : ↥M→Bool) (n t L r : ℕ)
    (hn : 0<n) (ht : 0<t) (hcap : p≤n*t) (hpow : p≤2^L)
    (hk : 2*n*L≤t) (hsize : r*(4*t)≤M.card) :
    2^r≤Fintype.card {y : ↥M→Bool // maskMass (fun i : ↥M=>v i.val.2-v i.val.1) y =
      maskMass (fun i : ↥M=>v i.val.2-v i.val.1) x} := by
  classical
  apply greedy_packed_rows hp (fun i : ↥M=>v i.val.2-v i.val.1) x Finset.univ
    (fun a _ b _ he=>matching_signed_injective M v h x he) _ n t L r hn ht hcap hpow hk
  · simpa using hsize
  · intro i hi
    have hh := sub_ne_zero.mpr (hnz i.val i.property)
    cases hx:x i <;> simp [signedWeight,hx,hh,sub_ne_zero.mpr (Ne.symm (hnz i.val i.property))]
#print axioms matched_row_packed
