import LowerBounds.Grover.FindAllJohnsonPotential
import LowerBounds.Grover.FindAllOracle

/-!
Generalized Johnson potentials. The original convention uses `(k+1)` targets.
`c i` is a gap multiplier. Nonnegativity is required only by later bounds.
-/

open scoped Matrix Polynomial
namespace FiniteJohnson
open GroverParallel Polynomial

noncomputable def gapDelta (N k : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i * jdelta N k i

noncomputable def gapTail (N k : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico j (k + 1), gapDelta N k c i

noncomputable def gapPoly (N k : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range (k + 2)) (jlam N k) (gapTail N k c)

noncomputable def gapValue (N k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    gapDelta N k c i * (1 - (N.choose i : ℝ) / (N.choose (k + 1) : ℝ))

noncomputable def gapPotential (α : Type*) [Fintype α] [DecidableEq α]
    (k : ℕ) (c : ℕ → ℝ) : Matrix (lev α (k + 1)) (lev α (k + 1)) ℝ :=
  aeval (johnson α (k + 1)) (gapPoly (Fintype.card α) k c) -
    Matrix.diagonal (fun S =>
      aeval (johnson α (k + 1)) (gapPoly (Fintype.card α) k c) S S)

lemma gapPoly_eval' (N k : ℕ) (c : ℕ → ℝ) (j : ℕ) (hN : 2 * (k + 1) ≤ N)
    (hj : j < k + 2) :
    (gapPoly N k c).eval (jlam N k j) = gapTail N k c j := by
  exact Lagrange.eval_interpolate_at_node (gapTail N k c)
    (jlam_injOn N k hN) (Finset.mem_range.mpr hj)

lemma gapTail_sub_succ (N k : ℕ) (c : ℕ → ℝ) (j : ℕ) (hj : j ≤ k) :
    gapTail N k c j - gapTail N k c (j + 1) = gapDelta N k c j := by
  unfold gapTail
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < k + 1)]
  ring

lemma gapPotential_diag (α : Type*) [Fintype α] [DecidableEq α]
    (k : ℕ) (c : ℕ → ℝ) (S : lev α (k + 1)) : gapPotential α k c S S = 0 := by
  simp [gapPotential]

/-- Removing a diagonal does not change a sign-parity difference. -/
lemma diagonal_removal_parity {ι : Type*} [DecidableEq ι]
    (G : Matrix ι ι ℝ) (σ : ι → ℝ) (hσ : ∀ i, σ i * σ i = 1) (i j : ι) :
    let Y := G - Matrix.diagonal (fun i => G i i)
    Y i j - σ i * Y i j * σ j = G i j - σ i * G i j * σ j := by
  dsimp only
  by_cases h : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_self, mul_zero, zero_mul]
    have hm : σ i * G i i * σ i = G i i := by
      calc
        σ i * G i i * σ i = G i i * (σ i * σ i) := by ring
        _ = G i i := by rw [hσ i, mul_one]
    rw [hm]
    ring
  · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h]

/-- The parity kernel is obtained by retaining exactly opposite parity entries. -/
lemma parity_difference_apply {ι : Type*} (G : ι → ι → ℝ) (σ : ι → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i j : ι) :
    G i j - σ i * G i j * σ j = if σ i = σ j then 0 else 2 * G i j := by
  rcases hσ i with hi | hi <;> rcases hσ j with hj | hj <;> norm_num [hi, hj] <;> ring

#print axioms gapPoly_eval'
#print axioms gapTail_sub_succ
#print axioms gapPotential_diag
#print axioms diagonal_removal_parity
#print axioms parity_difference_apply
end FiniteJohnson
