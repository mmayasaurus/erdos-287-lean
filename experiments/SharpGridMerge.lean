import Mathlib.Tactic
namespace Erdos287
/-- One-sided bounded Frobenius coverage. The Bezout coefficients
are explicit so this also works for integer-scaled signed menus. -/
theorem bounded_grid_lower (a b A B t u v : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hbez : a*u+b*v=1)
    (hA : b-1  ≤  A) (ht : (a-1)*(b-1)  ≤  t)
    (hupper : t  ≤  b*B) :
    ∃ i j : ℤ, 0  ≤  i ∧ i  ≤  A ∧ 0  ≤  j ∧ j  ≤  B ∧ a * i + b * j = t := by
  let i := (t*u)%b
  let j := t*v+a*((t*u)/b)
  have hi0 : 0 ≤ i := Int.emod_nonneg _ (ne_of_gt hb)
  have hib : i < b := Int.emod_lt_of_pos _ hb
  have hia : i ≤ A := by omega
  have hdiv : i+b*((t*u)/b)=t*u := Int.emod_add_mul_ediv _ _
  have hsum : a*i+b*j=t := by
    dsimp [j]
    calc
      _ = a*(i+b*((t*u)/b))+b*(t*v) := by ring
      _ = t*(a*u+b*v) := by rw [hdiv]; ring
      _ = t := by rw [hbez]; ring
  have hj0 : 0 ≤ j := by
    by_contra h
    have h1 : i ≤ b-1 := by omega
    have h2 : j ≤  -1 := by omega
    nlinarith only [hsum,ht,mul_le_mul_of_nonneg_left h1 ha.le,
      mul_le_mul_of_nonneg_left h2 hb.le]
  have hjB : j ≤ B := by
    by_contra h
    have h' : B < j := by omega
    have h1 := mul_lt_mul_of_pos_left h' hb
    nlinarith only [hsum,hupper,h1,mul_nonneg ha.le hi0]
  exact ⟨i,j,hi0,hia,hj0,hjB,hsum⟩

/-- Two complete finite integer grids have a complete merged central
run. The endpoint trim is the sharp Frobenius conductor, rather than
a full common period. A and B are the maximum indices. -/
theorem bounded_grid_merge_sharp (a b A B t u v : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hbez : a*u+b*v=1)
    (hA : b-1 ≤ A) (hB : a-1 ≤ B)
    (ht : (a-1)*(b-1) ≤ t) (hT : t ≤ a*A+b*B-(a-1)*(b-1)) :
    ∃ i j : ℤ, 0  ≤  i ∧ i  ≤  A ∧ 0  ≤  j ∧ j  ≤  B ∧ a * i + b * j = t := by
  by_cases h : t ≤ b*B
  · exact bounded_grid_lower a b A B t u v ha hb hbez hA ht h
  by_cases h' : t ≤ a*A
  · obtain ⟨j,i,hj0,hjB,hi0,hiA,eq⟩ :=
      bounded_grid_lower b a B A t v u hb ha (by linarith)
        hB (by rw [mul_comm]; exact ht) h'
    exact ⟨i,j,hi0,hiA,hj0,hjB,by linarith⟩
  · have ht' : (a-1)*(b-1) ≤ a*A+b*B-t := by linarith
    have hu : a*A+b*B-t ≤ b*B := by linarith
    obtain ⟨i,j,hi0,hiA,hj0,hjB,eq⟩ :=
      bounded_grid_lower a b A B (a*A+b*B-t) u v ha hb hbez hA ht' hu
    exact ⟨A-i,B-j,by omega,by omega,by omega,by omega,by
      calc
        _ = a*A+b*B-(a*i+b*j) := by ring
        _ = t := by rw [eq]; ring⟩


/-- When both steps exceed one, the point immediately before the
guaranteed central run cannot be represented, even without upper
bounds on the indices. -/
theorem bounded_grid_trim_optimal (a b u v : ℤ)
    (ha : 1 < a) (hb : 1 < b) (hbez : a*u+b*v=1) :
    ¬ ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ a*i+b*j=(a-1)*(b-1)-1 := by
  rintro ⟨i,j,hi,hj,heq⟩
  have hstep : a*(i+1)=b*(a-j-1) := by nlinarith only [heq]
  have hdiv : i+1=b*(u*(a-j-1)+v*(i+1)) := by
    calc
      _ = (a*u+b*v)*(i+1) := by rw [hbez]; ring
      _ = u*(a*(i+1))+b*v*(i+1) := by ring
      _ = _ := by rw [hstep]; ring
  have hpos : 0 < u*(a-j-1)+v*(i+1) := by
    by_contra hn
    have hnon : u*(a-j-1)+v*(i+1) ≤ 0 := by omega
    nlinarith only [hi,hdiv,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b) hnon]
  have hone : 1 ≤ u*(a-j-1)+v*(i+1) := by omega
  have hib : b ≤ i+1 := by nlinarith only [hdiv,mul_le_mul_of_nonneg_left hone (by linarith : 0 ≤ b)]
  nlinarith only [hstep,mul_le_mul_of_nonneg_left hib (by linarith : 0 ≤ a),
    mul_pos (by linarith : 0<b) (by omega : 0 < j+1)]

/-- Transfer the complete integer run to two translated rational menus,
with no conditions on the signs of their initial points. -/
theorem translated_grid_merge_sharp (a b A B t u v : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hbez : a*u+b*v=1)
    (hA : b-1 ≤ A) (hB : a-1 ≤ B)
    (ht : (a-1)*(b-1) ≤ t) (hT : t ≤ a*A+b*B-(a-1)*(b-1))
    (x y h : ℚ) (F G : ℚ → Prop)
    (hF : ∀ i : ℤ, 0 ≤ i → i ≤ A → F (x+i*a*h))
    (hG : ∀ j : ℤ, 0 ≤ j → j ≤ B → G (y+j*b*h)) :
    ∃ X Y : ℚ, F X ∧ G Y ∧ X+Y=x+y+t*h := by
  obtain ⟨i,j,hi,hiA,hj,hjB,heq⟩ :=
    bounded_grid_merge_sharp a b A B t u v ha hb hbez hA hB ht hT
  refine ⟨x+i*a*h,y+j*b*h,hF i hi hiA,hG j hj hjB,?_⟩
  have hr : (a:ℚ)*i+(b:ℚ)*j=t := by exact_mod_cast heq
  calc
    _ = x+y+((a:ℚ)*i+(b:ℚ)*j)*h := by ring
    _ = _ := by rw [hr]

#print axioms bounded_grid_merge_sharp
#print axioms bounded_grid_trim_optimal
#print axioms translated_grid_merge_sharp
end Erdos287
