module
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- A bounded integer contact cycle has equal products once its
base parameter exceeds its accumulated signed error. -/
theorem contact_cycle_balance (A B p E : ℤ)
    (hp : 0 < p) (he : (A-B)*p = E) (hb : |E| < p) :
    A = B ∧ E = 0 := by
  have hdiv : p ∣ E := ⟨A-B, by linarith [mul_comm (A-B) p]⟩
  have hn : E = 0 := by
    have ha : E.natAbs < p.natAbs := by
      exact_mod_cast (show (E.natAbs : ℤ) < (p.natAbs : ℤ) by
        rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hp]
        exact hb)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv ha
  rw [hn] at he
  exact ⟨by rcases mul_eq_zero.mp he with h | h <;> omega,hn⟩

/-- The affine transformation represented by a chain of contacts.
Each contact a*p-b*q=e sends the accumulated identity to the next
node. This works for arbitrary integer labels and cofactors. -/
def contactChain : List (ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ
  | [] => (1,1,0)
  | (a,b,e) :: rest =>
    let (A,B,E) := contactChain rest
    (a*A,b*B,e*A+b*E)

def contactWalk : List (ℤ × ℤ × ℤ) → ℤ → ℤ → Prop
  | [], p,q => p=q
  | (a,b,e)::rest,p,q => ∃ r : ℤ, a*p-b*r=e ∧ contactWalk rest r q

theorem contact_chain_identity (L : List (ℤ × ℤ × ℤ)) (p q : ℤ)
    (h : contactWalk L p q) :
    (contactChain L).1*p - (contactChain L).2.1*q = (contactChain L).2.2 := by
  induction L generalizing p q with
  | nil =>
    simp [contactWalk] at h
    simp [contactChain,h]
  | cons v L ih =>
    rcases v with ⟨a,b,e⟩
    obtain ⟨r,hr,hw⟩ := h
    have hh := ih r q hw
    simp only [contactChain]
    rcases hC : contactChain L with ⟨A,B,E⟩
    simp [hC] at hh ⊢
    calc
      a*A*p - b*B*q = A*(a*p-b*r)+b*(A*r-B*q) := by ring
      _ = e*A+b*E := by rw [hr,hh]; ring

theorem contact_walk_closed_balance (L : List (ℤ × ℤ × ℤ)) (p : ℤ)
    (hp : 0 < p) (h : contactWalk L p p)
    (hb : |(contactChain L).2.2| < p) :
    (contactChain L).1 = (contactChain L).2.1 ∧ (contactChain L).2.2 = 0 := by
  apply contact_cycle_balance _ _ p _ hp _ hb
  have hh := contact_chain_identity L p p h
  linarith [sub_mul (contactChain L).1 (contactChain L).2.1 p]

/-- Concrete triangle identity: a product mismatch forces a bounded p. -/
theorem contact_triangle_identity (a b c d e f u v w p q r : ℤ)
    (h1 : a*p-b*q=u) (h2 : c*q-d*r=v) (h3 : e*r-f*p=w) :
    (a*c*e-b*d*f)*p = u*c*e+b*v*e+b*d*w := by
  calc
    _ = c*e*(a*p-b*q)+b*e*(c*q-d*r)+b*d*(e*r-f*p) := by ring
    _ = _ := by rw [h1,h2,h3]; ring

/-- A triangle with bounded cofactors and unit contacts is balanced
once its base is larger than 3 K². -/
theorem contact_triangle_bounded (a b c d e f u v w p q r K : ℤ)
    (hK : 0 ≤ K) (hp : 3*K^2 < p)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hd : |d| ≤ K) (he : |e| ≤ K) (hf : |f| ≤ K)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (h1 : a*p-b*q=u) (h2 : c*q-d*r=v) (h3 : e*r-f*p=w) :
    a*c*e=b*d*f ∧ u*c*e+b*v*e+b*d*w=0 := by
  have hprod (x y z : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ K) (hz : |z| ≤ K) :
      |x*y*z| ≤ K^2 := by
    rw [abs_mul,abs_mul]
    have hxy : |x| * |y| ≤ 1*K :=
      mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    have hxyz := mul_le_mul hxy hz (abs_nonneg z) (by positivity : 0 ≤ 1*K)
    nlinarith
  have hE : |u*c*e+b*v*e+b*d*w| < p := by
    have hA := hprod u c e hu hc he
    have hB := hprod v b e hv hb he
    have hC := hprod w b d hw hb hd
    rw [mul_comm v b] at hB
    rw [show w*b*d=b*d*w by ring] at hC
    have hh := (abs_add_le (u*c*e+b*v*e) (b*d*w)).trans
      (add_le_add_left (abs_add_le (u*c*e) (b*v*e)) _)
    linarith
  exact contact_cycle_balance _ _ p _ (by nlinarith) (contact_triangle_identity a b c d e f u v w p q r h1 h2 h3) hE

theorem balanced_prime_triangle_fixture :
    Nat.Prime 101 ∧ Nat.Prime 151 ∧ Nat.Prime 227 ∧
    (3*101-2*151 : ℤ)=1 ∧ (3*151-2*227 : ℤ)= -1 ∧
    (4*227-9*101 : ℤ)= -1 := by norm_num

/-- Product and error envelope for any chain. Using the exact
length L as a factor (rather than L−1) gives a simple uniform bound. -/
theorem contact_chain_envelope (L : List (ℤ × ℤ × ℤ)) (K : ℤ)
    (hK : 1 ≤ K)
    (h : ∀ v ∈ L, |v.1| ≤ K ∧ |v.2.1| ≤ K ∧ |v.2.2| ≤ 1) :
    |(contactChain L).1| ≤ K^L.length ∧
    |(contactChain L).2.1| ≤ K^L.length ∧
    |(contactChain L).2.2| ≤ (L.length : ℤ)*K^L.length := by
  induction L with
  | nil => simp [contactChain]
  | cons v L ih =>
    rcases v with ⟨a,b,e⟩
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    obtain ⟨ha,hb,he⟩ := h (a,b,e) (by simp)
    rcases hC : contactChain L with ⟨A,B,E⟩
    simp only [hC] at ht
    obtain ⟨hA,hB,hE⟩ := ht
    simp only [contactChain,hC,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_one]
    have hp : 0 ≤ K^L.length := by positivity
    have h1 : |a*A| ≤ K^L.length*K := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul hA ha (abs_nonneg _) hp
    have h2 : |b*B| ≤ K^L.length*K := by
      rw [abs_mul,mul_comm]
      exact mul_le_mul hB hb (abs_nonneg _) hp
    have h3 : |e*A| ≤ K^L.length := by
      rw [abs_mul]
      simpa using mul_le_mul he hA (abs_nonneg _) (by norm_num : (0:ℤ)≤1)
    have h4 : |b*E| ≤ K*((L.length:ℤ)*K^L.length) := by
      rw [abs_mul]
      exact mul_le_mul hb hE (abs_nonneg _) (by omega)
    refine ⟨h1,h2,?_⟩
    have h5 := (abs_add_le (e*A) (b*E)).trans (add_le_add h3 h4)
    have h6 : K^L.length ≤ K^L.length*K := by
      nlinarith
    nlinarith
/-- At a sufficiently large prime, any bounded closed walk is
exactly balanced, regardless of its length. -/
theorem bounded_contact_walk_balance (L : List (ℤ × ℤ × ℤ)) (p K : ℤ)
    (hK : 1 ≤ K) (hp : (L.length:ℤ)*K^L.length < p)
    (hL : ∀ v ∈ L, |v.1| ≤ K ∧ |v.2.1| ≤ K ∧ |v.2.2| ≤ 1)
    (hw : contactWalk L p p) :
    (contactChain L).1 = (contactChain L).2.1 ∧ (contactChain L).2.2 = 0 := by
  have he := (contact_chain_envelope L K hK hL).2.2
  apply contact_walk_closed_balance L p _ hw (lt_of_le_of_lt he hp)
  exact lt_of_le_of_lt (by positivity) hp

/-- Even two separate contact equations force determinant zero
when their coefficients are bounded and the common row label is large. -/
theorem double_contact_balance (a b c d u v p q K : ℤ)
    (hK : 0 ≤ K) (hp : 2*K < p)
    (hb : |b| ≤ K) (hd : |d| ≤ K)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h1 : a*p-b*q=u) (h2 : c*p-d*q=v) :
    a*d=b*c ∧ d*u-b*v=0 := by
  have he : (a*d-b*c)*p=d*u-b*v := by
    calc
      _ = d*(a*p-b*q)-b*(c*p-d*q) := by ring
      _ = _ := by rw [h1,h2]
  have hdu : |d*u| ≤ K := by
    rw [abs_mul]
    simpa using mul_le_mul hd hu (abs_nonneg _) hK
  have hbv : |b*v| ≤ K := by
    rw [abs_mul]
    simpa using mul_le_mul hb hv (abs_nonneg _) hK
  have habs : |d*u-b*v| ≤ |d*u|+|b*v| := by
    simpa [sub_eq_add_neg] using abs_add_le (d*u) (-(b*v))
  exact contact_cycle_balance _ _ _ _ (by omega) he (by linarith)
#print axioms bounded_contact_walk_balance
#print axioms double_contact_balance
#print axioms contact_chain_envelope
#print axioms contact_triangle_bounded
#print axioms balanced_prime_triangle_fixture
#print axioms contact_cycle_balance
#print axioms contact_chain_identity
#print axioms contact_walk_closed_balance
#print axioms contact_triangle_identity
end Erdos287
