import ComponentImbalanceSum
open scoped BigOperators
namespace TwoComponent109
def fixed : List ℕ :=
 [25,28,31,33,35,36,37,38,40,43,44,45,46,48,51,54,57,58,59,60,63,65,67,69,71,74,77,80,82,84,87,90,93,95,97,100,103,106,109,
 30,42,53,56,62,73,79,86,89,92,99,102,105]
def D : ℕ := 8459186303771933270031071135011330564571916235200
def base : ℕ := (fixed.map fun d=>D/d).sum+D/27+D/108+D/50+D/76
def w0 : ℕ := D/26-D/27
def w1 : ℕ := D/107-D/108
def w2 : ℕ := D/49-D/50
def w3 : ℕ := D/75-D/76
def N (x y z t : Bool) : ℕ := base+(if x then w0 else 0)+(if y then w1 else 0)+(if z then w2 else 0)+(if t then w3 else 0)
def termSum (x y z t : Bool) : ℚ := (fixed.map fun n=>(1:ℚ)/n).sum+
    (if x then (1:ℚ)/26 else 1/27)+(if y then (1:ℚ)/107 else 1/108)+
    (if z then (1:ℚ)/49 else 1/50)+(if t then (1:ℚ)/75 else 1/76)
set_option maxHeartbeats 0
theorem transfer (x y z t : Bool) : (D:ℚ)*termSum x y z t=(N x y z t:ℚ) := by
  cases x <;> cases y <;> cases z <;> cases t <;> decide +kernel
theorem component_rows (x y z t : Bool) (h : N x y z t=D) : x≠y ∧ z≠t := by
  have h9 := congrArg (fun n:ℕ=>n%9) h
  have h5 := congrArg (fun n:ℕ=>n%5) h
  have hres9 : ∀ a b c d : Bool,N a b c d%9=(6+(if a then 3 else 0)+(if b then 3 else 0))%9 := by
    decide +kernel
  have hres5 : ∀ a b c d : Bool,N a b c d%5=(4+(if c then 1 else 0)+(if d then 1 else 0))%5 := by
    decide +kernel
  rw [hres9,show D%9=0 by decide +kernel] at h9
  rw [hres5,show D%5=0 by decide +kernel] at h5
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all
def C : Fin 2 → ℤ := ![(w0:ℤ)+w1,(w2:ℤ)+w3]
def A : Fin 2 → ℤ := ![(w0:ℤ),(w2:ℤ)]
theorem exact_components (x z : Bool) :
    (N x (!x) z (!z):ℤ)=(base:ℤ)+∑ i : Fin 2,if (![x,z] : Fin 2→Bool) i then A i else C i-A i := by
  cases x <;> cases z <;> decide +kernel
theorem imbalance_menu_rejects (x z : Bool) :
    2*((D:ℤ)-(base:ℤ))-(∑ i : Fin 2,C i)≠
      ∑ i : Fin 2,if (![x,z] : Fin 2→Bool) i then (2*A i-C i) else -(2*A i-C i) := by
  cases x <;> cases z <;> decide +kernel
theorem joint_rejection (x y z t : Bool) : N x y z t≠D := by
  intro h
  obtain ⟨hxy,hzt⟩ := component_rows x y z t h
  have hy : y= !x := by cases x <;> cases y <;> simp_all
  have ht : t= !z := by cases z <;> cases t <;> simp_all
  subst y; subst t
  have hh := exact_components x z
  rw [h] at hh
  exact imbalance_menu_rejects x z ((imbalance_target_iff A C ![x,z] base D).mp hh)
theorem actual_exclusion (x y z t : Bool) : termSum x y z t≠1 := by
  intro h
  have he := transfer x y z t
  rw [h,mul_one] at he
  exact joint_rejection x y z t (by exact_mod_cast he.symm)
theorem feasible_mass_envelope :
    N false true false true<D ∧ D<N true false true false := by decide +kernel
#print axioms actual_exclusion
#print axioms feasible_mass_envelope
end TwoComponent109
