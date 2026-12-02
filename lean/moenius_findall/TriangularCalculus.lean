import Mathlib

/-! Polynomial calculus for a diagonal plus one bipartite direction. -/

open scoped Matrix Polynomial
namespace FiniteJohnson.TriangularCalculus
open Polynomial

def mask {ι : Type} (R g : Matrix ι ι ℝ) : Matrix ι ι ℝ := fun i j => R i j*g i j

lemma mask_mul_mask {ι : Type} [Fintype ι]
    (R g h : Matrix ι ι ℝ) (hR : ∀ i k j, R i k*R k j=0) :
    mask R g*mask R h=0 := by
  ext i j
  simp only [Matrix.mul_apply,mask,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  calc
    R i k*g i k*(R k j*h k j) = (R i k*R k j)*(g i k*h k j) := by ring
    _ = 0 := by rw [hR]; ring

lemma masked_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : ∀ i k j, R i k*R k j=0)
    (f g : ι → ℝ) (u v : Matrix ι ι ℝ) :
    (Matrix.diagonal f+mask R u)*(Matrix.diagonal g+mask R v) =
      Matrix.diagonal (fun i => f i*g i)+
        mask R (fun i j => f i*v i j+u i j*g j) := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,mask_mul_mask R u v hR]
  ext i j
  simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.zero_apply,mask,Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    ring
  · ring

noncomputable def dividedDifference (q : ℝ[X]) (x y : ℝ) : ℝ := (q.eval x-q.eval y)/(x-y)

private theorem induction_mulX {P : ℝ[X] → Prop} (hC : ∀ a, P (C a))
    (hadd : ∀ p q, P p → P q → P (p+q)) (hX : ∀ p, P p → P (p*X))
    (p : ℝ[X]) : P p := by
  refine Polynomial.induction_on p hC hadd ?_
  intro n a h
  have he : C a*X^(n+1)=C a*X^n*X := by ring
  rw [he]
  exact hX _ h

/-- An exact formula, with no spectral theorem or limiting argument. -/
theorem polynomial_formula {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : Function.Injective d) (R : Matrix ι ι ℝ)
    (hdiag : ∀ i, R i i=0) (hR : ∀ i k j, R i k*R k j=0) (q : ℝ[X]) :
    aeval (Matrix.diagonal d+R) q =
      Matrix.diagonal (fun i => q.eval (d i))+
        mask R (fun i j => dividedDifference q (d i) (d j)) := by
  induction q using induction_mulX with
  | hC c =>
    ext i j
    simp [aeval_C,Algebra.algebraMap_eq_smul_one,dividedDifference,mask,Matrix.diagonal_apply,
      Matrix.one_apply]
  | hadd p q hp hq =>
    rw [map_add,hp,hq]
    ext i j
    simp only [Matrix.add_apply,Matrix.diagonal_apply,mask,eval_add,dividedDifference]
    split_ifs <;> ring
  | hX p hp =>
    have hA : Matrix.diagonal d+R=Matrix.diagonal d+mask R (fun _ _ => 1) := by
      congr 1
      ext i j
      simp [mask]
    rw [map_mul,aeval_X,hp,hA]
    erw [masked_product R hR]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.add_apply,Matrix.diagonal_apply,mask,hdiag,eval_mul,eval_X]
    · have hne : d i-d j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hd h))
      simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hij,mask,eval_mul,eval_X,
        dividedDifference,zero_add,mul_one]
      field_simp [hne]
      ring

end FiniteJohnson.TriangularCalculus
