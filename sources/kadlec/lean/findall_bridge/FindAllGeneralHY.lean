/-
Copyright 2026 Robert Kadlec

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FindAllLapR
import JointFindAllCore
import LowerBounds.Grover.FindAllJohnsonPotential
import LowerBounds.Grover.FindAllTrace
import LowerBounds.Grover.FindAllOracle
import Mathlib

/-!
# General Finite-`N` Non-Decomposed Johnson Block Bound (`YpotC_HY_general`) for ALL `(m, k)`

Proves the general finite-`N` bridge for the non-decomposed Johnson Bose–Mesner potential
`YpotC α k c` across the entire `(m, k)` grid (all `m ≥ 1`, all `k ≥ 0`, all subset sizes
`B.card ≤ m`, without `B`-side eigenvalue decomposition or spectral theory):

1. `YpotC_diag`, `YpotC_sum`, `FLC_lower`: diagonal vanishing, exact entry sum
   `∑ S, ∑ S', YpotC α k c S S' = C(N, k + 1) * FLC N k c`, and uniform asymptotic lower bound
   `(1 / 2 - 2 (k + 1) / N) * (∑ i < k + 1, c i / √(k + 1 - i)) * √N ≤ FLC N k c`.
2. `proj_ip_approx`: 25-line abstract orthogonal-idempotent inner-product perturbation lemma
   turning `A *ᵥ x = d • x + r`, `A *ᵥ x' = d' • x' + r'` (`x ⬝ᵥ x' = 0`) into an exact
   first-order formula for `x ⬝ᵥ (P *ᵥ x')` with remainder `≤ 2 W ‖r‖₂ ‖r'‖₂ / g²`.
3. `YpotC_HY_general`: for any `m ≥ 1`, `k : ℕ`, nonnegative weights `c : ℕ → ℝ`, and slack
   `δ > 0` such that every shifted limiting tridiagonal block `b < k + 1` satisfies
   `|tridiagQuad (min m (k + 1 - b)) (fun t => c (b + t) * spinWeight m t) z| ≤ (1 - δ) * sqNorm z`,
   there exists a uniform threshold `N₀ : ℕ` such that for EVERY finite type `α` with
   `N₀ ≤ Fintype.card α`, EVERY `B : Finset α` with `B.card ≤ m`, and EVERY `d : ℕ`:
     `HY (d := d) (YpotC α k c) (signB B)`.
-/

open scoped Matrix Polynomial
open Polynomial

namespace GroverParallel

/-! ### 1. Generalized Johnson potential `YpotC`, parity sign `signB`, sum & lower bound -/

/-- Weighted Johnson spectral increment `c i * jdelta N k i`. -/
noncomputable def jdeltaC (N k : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i * jdelta N k i

/-- Weighted Johnson spectral value `jwC N k c j = ∑_{i=j}^{k} jdeltaC N k c i`. -/
noncomputable def jwC (N k : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico j (k + 1), jdeltaC N k c i

/-- Lagrange interpolation polynomial of `(jlam N k j, jwC N k c j)` on `range (k + 2)`. -/
noncomputable def jpolyC (N k : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range (k + 2)) (jlam N k) (jwC N k c)

/-- Weighted finite-`N` Johnson floor value `FLC N k c`. -/
noncomputable def FLC (N k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), jdeltaC N k c i * (1 - (N.choose i : ℝ) / (N.choose (k + 1) : ℝ))

/-- Generalized zero-diagonal Johnson potential matrix `YpotC α k c` on `(k + 1)`-subsets. -/
noncomputable def YpotC (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) (c : ℕ → ℝ) :
    Matrix (lev α (k + 1)) (lev α (k + 1)) ℝ :=
  aeval (johnson α (k + 1)) (jpolyC (Fintype.card α) k c) -
    Matrix.diagonal (fun S => aeval (johnson α (k + 1)) (jpolyC (Fintype.card α) k c) S S)

/-- Parity sign vector `σ_B(S) = (-1)^{|S ∩ B|}` for a subset `B : Finset α`. -/
def signB {α : Type*} [DecidableEq α] {r : ℕ} (B : Finset α) : lev α r → ℝ :=
  fun S => (-1 : ℝ) ^ (S.1 ∩ B).card

theorem YpotC_diag (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) (c : ℕ → ℝ)
    (S : lev α (k + 1)) : YpotC α k c S S = 0 := by
  unfold YpotC; simp

theorem jpolyC_eval' (N k j : ℕ) (c : ℕ → ℝ) (hN : 2 * (k + 1) ≤ N) (hj : j < k + 2) :
    (jpolyC N k c).eval (jlam N k j) = jwC N k c j :=
  Lagrange.eval_interpolate_at_node (jwC N k c) (jlam_injOn N k hN) (Finset.mem_range.mpr hj)

theorem jwC_sub_succ (N k : ℕ) (c : ℕ → ℝ) {i : ℕ} (hi : i < k + 1) :
    jwC N k c i - jwC N k c (i + 1) = jdeltaC N k c i := by
  unfold jwC
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

private lemma vsl_iteC {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) (P : Finset α → Prop)
    [DecidablePred P] :
    (∑ T : lev α r, if P T.1 then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (Finset α)).filter (fun T => T.card = r ∧ P T)).card : ℝ) := by
  have h := Finset.sum_subtype (p := fun T : Finset α => T.card = r) (F := inferInstance)
    ((Finset.univ : Finset (Finset α)).filter (fun T => T.card = r)) (by simp)
    (fun T => if P T then (1 : ℝ) else 0)
  rw [← h, Finset.sum_boole, Finset.filter_filter]

private lemma vsl_superC {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) (m : ℕ)
    (hU : U.card ≤ m) :
    ((Finset.univ : Finset (Finset α)).filter (fun S => S.card = m ∧ U ⊆ S)).card
      = (Fintype.card α - U.card).choose (m - U.card) := by
  have h1 : (Finset.univ \ U).card = Fintype.card α - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
  have key : ∀ V : Finset α, V ⊆ Finset.univ \ U → V ∩ U = ∅ := by
    intro V hv
    ext a
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro ha haU
    have := hv ha
    simp at this
    exact this haU
  rw [← h1, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun S => S \ U) (fun V => V ∪ U) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hc, hs⟩ := hS
    have := Finset.card_sdiff_add_card_eq_card hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, by omega⟩
  · intro V hV
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hV
    obtain ⟨hv, hc⟩ := hV
    have hi := key V hv
    have := Finset.card_union_add_card_inter V U
    rw [hi, Finset.card_empty] at this
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, Finset.subset_union_right⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.sdiff_union_of_subset hS.2
  · intro V hV
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hV
    obtain ⟨hv, hc⟩ := hV
    show (V ∪ U) \ U = V
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · intro ha
      refine ⟨Or.inl ha, ?_⟩
      have := hv ha
      simpa using this

private lemma up_colsumC {α : Type} [Fintype α] [DecidableEq α] (k : ℕ)
    (hk : k ≤ Fintype.card α) (T : lev α k) :
    ∑ S : lev α (k + 1), up α k S T = (Fintype.card α : ℝ) - k := by
  have e0 : ∑ S : lev α (k + 1), up α k S T =
      ∑ S : lev α (k + 1), if T.1 ⊆ S.1 then (1 : ℝ) else 0 := rfl
  have e2 := vsl_iteC (α := α) (k + 1) (fun S => T.1 ⊆ S)
  have hT := T.2
  rw [e0, e2, vsl_superC T.1 (k + 1) (by omega), hT]
  have h1 : k + 1 - k = 1 := by omega
  rw [h1, Nat.choose_one_right, Nat.cast_sub hk]

private lemma up_rowsumC {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (S : lev α (k + 1)) :
    ∑ T : lev α k, up α k S T = (k : ℝ) + 1 := by
  have e0 : ∑ T : lev α k, up α k S T = ∑ T : lev α k, if T.1 ⊆ S.1 then (1 : ℝ) else 0 := rfl
  have e2 := vsl_iteC (α := α) k (fun T => T ⊆ S.1)
  have hf : ((Finset.univ : Finset (Finset α)).filter (fun T => T.card = k ∧ T ⊆ S.1)) =
      Finset.powersetCard k S.1 := by
    ext T; simp [Finset.mem_powersetCard, and_comm]
  rw [e0, e2, hf, Finset.card_powersetCard, S.2]
  simp [Nat.choose_succ_self_right]

private theorem johnson_mulVec_oneC (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
    (hk : k ≤ Fintype.card α) :
    johnson α (k + 1) *ᵥ (1 : lev α (k + 1) → ℝ) =
      jlam (Fintype.card α) k 0 • (1 : lev α (k + 1) → ℝ) := by
  have hA := johnson_eq α k
  have h1 : (up α k)ᵀ *ᵥ (1 : lev α (k + 1) → ℝ) = fun _ => (Fintype.card α : ℝ) - k := by
    funext T
    have : ((up α k)ᵀ *ᵥ (1 : lev α (k + 1) → ℝ)) T = ∑ S, up α k S T := by
      simp [Matrix.mulVec, dotProduct]
    rw [this, up_colsumC k hk]
  have h2 : (up α k) *ᵥ (fun _ : lev α k => (Fintype.card α : ℝ) - k) =
      fun _ => ((Fintype.card α : ℝ) - k) * ((k : ℝ) + 1) := by
    funext S
    have : ((up α k) *ᵥ (fun _ : lev α k => (Fintype.card α : ℝ) - k)) S =
        ∑ T, up α k S T * ((Fintype.card α : ℝ) - k) := by
      simp [Matrix.mulVec, dotProduct]
    rw [this, ← Finset.sum_mul, up_rowsumC]; ring
  rw [hA, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h1, h2, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  funext S
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, jlam, Nat.cast_zero]
  ring

private theorem aeval_mulVec_constC {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (v : n → ℝ) (a : ℝ) (h : A *ᵥ v = a • v) (q : ℝ[X]) :
    aeval A q *ᵥ v = q.eval a • v := by
  have hpow : ∀ m : ℕ, A ^ m *ᵥ v = a ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial m b =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow, smul_smul]

private noncomputable def mmC (M i : ℕ) : ℝ :=
  (Nat.choose M i : ℝ) - (if i = 0 then 0 else (Nat.choose M (i - 1) : ℝ))

private theorem mmC_sum (M r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), mmC M i = (Nat.choose M r : ℝ) := by
  induction r with
  | zero => simp [mmC]
  | succ r ih => rw [Finset.sum_range_succ, ih]; simp [mmC]

private theorem swap_sumC (m d : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), m i * ∑ l ∈ Finset.Ico i (K + 1), d l =
      ∑ l ∈ Finset.range (K + 1), d l * ∑ i ∈ Finset.range (l + 1), m i := by
  have h1 : ∀ i, ∑ l ∈ Finset.Ico i (K + 1), d l =
      ∑ l ∈ Finset.range (K + 1), if i ≤ l then d l else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext l; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ∀ i, m i * ∑ l ∈ Finset.Ico i (K + 1), d l =
      ∑ l ∈ Finset.range (K + 1), if i ≤ l then m i * d l else 0 := by
    intro i
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l < K + 1 := Finset.mem_range.mp hl
  calc ∑ i ∈ Finset.range (K + 1), (if i ≤ l then m i * d l else 0)
      = ∑ i ∈ Finset.range (l + 1), m i * d l := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    _ = d l * ∑ i ∈ Finset.range (l + 1), m i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Exact total entry sum of the generalized Johnson potential `YpotC α k c`. -/
theorem YpotC_sum (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) (c : ℕ → ℝ)
    (hN : 2 * (k + 1) ≤ Fintype.card α) :
    ∑ S, ∑ S', YpotC α k c S S' =
      ((Fintype.card α).choose (k + 1) : ℝ) * FLC (Fintype.card α) k c := by
  set P : Matrix (lev α (k + 1)) (lev α (k + 1)) ℝ :=
    aeval (johnson α (k + 1)) (jpolyC (Fintype.card α) k c) with hP
  have hY : ∑ S, ∑ S', YpotC α k c S S' = ∑ S, ∑ S', P S S' - Matrix.trace P := by
    unfold YpotC
    simp only [← hP, Matrix.sub_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hcard : ∀ r, Fintype.card (lev α r) = Nat.choose (Fintype.card α) r :=
    fun r => Fintype.card_finset_len r
  have hrow : ∑ S, ∑ S', P S S' =
      ((Fintype.card α).choose (k + 1) : ℝ) * jwC (Fintype.card α) k c 0 := by
    have h1 := johnson_mulVec_oneC α k (by omega)
    have h2 := aeval_mulVec_constC (johnson α (k + 1)) 1 _ h1 (jpolyC (Fintype.card α) k c)
    have h3 : ∀ S, ∑ S', P S S' = jwC (Fintype.card α) k c 0 := by
      intro S
      have e1 : (P *ᵥ (1 : lev α (k + 1) → ℝ)) S = ∑ S', P S S' := by
        simp [Matrix.mulVec, dotProduct]
      have e2 : (P *ᵥ (1 : lev α (k + 1) → ℝ)) S = jwC (Fintype.card α) k c 0 := by
        rw [hP, h2]
        simp [jpolyC_eval' (Fintype.card α) k 0 c hN (by omega)]
      rw [← e1, e2]
    simp only [h3, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hcomm : ∀ r : ℕ, R (up α) r = L (up α) r +
      (((Fintype.card α : ℕ) : ℝ) - 2 * (r : ℝ)) • 1 := by
    intro r
    cases r with
    | zero =>
      have h := down_up_zero α
      show (up α 0)ᵀ * up α 0 = 0 + _
      rw [h]; simp
    | succ r =>
      have h := up_down_comm α r
      show (up α (r + 1))ᵀ * up α (r + 1) = up α r * (up α r)ᵀ + _
      rw [show (((Fintype.card α : ℕ) : ℝ) - 2 * ((r + 1 : ℕ) : ℝ)) =
        (Fintype.card α : ℝ) - 2 * ((r : ℝ) + 1) by push_cast; ring]
      exact sub_eq_iff_eq_add'.mp h
  have hPcomp : P = aeval (L (up α) (k + 1))
      ((jpolyC (Fintype.card α) k c).comp (X - C ((k : ℝ) + 1))) := by
    have hA : aeval (L (up α) (k + 1)) (X - C ((k : ℝ) + 1)) = johnson α (k + 1) := by
      show aeval (up α k * (up α k)ᵀ) _ = _
      rw [johnson_eq α k, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [hP, Polynomial.aeval_comp, hA]
  have htr : Matrix.trace P =
      ∑ i ∈ Finset.range (k + 2), mmC (Fintype.card α) i * jwC (Fintype.card α) k c i := by
    rw [hPcomp, trace_L (Lv := lev α) (up α) (Fintype.card α) hcomm hcard (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k + 2 := Finset.mem_range.mp hi
    have hev : e ((Fintype.card α : ℕ) : ℝ) (k + 1) i - ((k : ℝ) + 1) =
        jlam (Fintype.card α) k i := by
      unfold e jlam; push_cast; ring
    rw [eval_comp, eval_sub, eval_X, eval_C, hev, jpolyC_eval' (Fintype.card α) k i c hN hi']
    rfl
  rw [hY, hrow, htr]
  have hB : ((Fintype.card α).choose (k + 1) : ℝ) ≠ 0 := by
    have : 0 < (Fintype.card α).choose (k + 1) := Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  have halg1 :
      ∑ i ∈ Finset.range (k + 2), mmC (Fintype.card α) i * jwC (Fintype.card α) k c i =
        ∑ l ∈ Finset.range (k + 1), jdeltaC (Fintype.card α) k c l * ((Fintype.card α).choose l : ℝ) := by
    have hlast : jwC (Fintype.card α) k c (k + 1) = 0 := by simp [jwC]
    rw [Finset.sum_range_succ, hlast, mul_zero, add_zero]
    simp only [jwC]
    rw [swap_sumC (mmC (Fintype.card α)) (jdeltaC (Fintype.card α) k c) k]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mmC_sum]
  rw [halg1]
  have hw0 : jwC (Fintype.card α) k c 0 =
      ∑ l ∈ Finset.range (k + 1), jdeltaC (Fintype.card α) k c l := by
    unfold jwC; rw [Finset.range_eq_Ico]
  rw [hw0, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold FLC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp [hB]

private lemma jdelta_lowerC (N k' i : ℕ) (hN : 4 * (k' + 1) ≤ N) (hi : i ≤ k') :
    Real.sqrt ((N : ℝ) - 2 * ((k' : ℝ) + 1)) / (2 * Real.sqrt ((k' : ℝ) + 1 - i)) ≤
      jdelta N k' i := by
  have hiR : (i : ℝ) ≤ k' := by exact_mod_cast hi
  have hNR : 4 * ((k' : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have hu : 0 < (k' : ℝ) + 1 - i := by linarith
  have hv : 0 < (N : ℝ) - k' - 1 - i := by linarith
  have hMv : (N : ℝ) - 2 * ((k' : ℝ) + 1) ≤ (N : ℝ) - k' - 1 - i := by linarith
  have key : Real.sqrt ((N : ℝ) - 2 * ((k' : ℝ) + 1)) * Real.sqrt ((N : ℝ) - k' - 1 - i) ≤
      (N : ℝ) - 2 * i := by
    have h1 := Real.sqrt_le_sqrt hMv
    have h2 := Real.mul_self_sqrt hv.le
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((N : ℝ) - k' - 1 - i))
    linarith
  unfold jdelta jc
  rw [Real.sqrt_mul hu.le]
  have hsu : 0 < Real.sqrt ((k' : ℝ) + 1 - i) := Real.sqrt_pos.2 hu
  have hsv : 0 < Real.sqrt ((N : ℝ) - k' - 1 - i) := Real.sqrt_pos.2 hv
  rw [div_le_div_iff₀ (mul_pos two_pos hsu) (mul_pos two_pos (mul_pos hsu hsv))]
  have h := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt ((k' : ℝ) + 1 - i))
  nlinarith [h]

private lemma choose_ratioC (N k' i : ℕ) (hN : 4 * (k' + 1) ≤ N) (hi : i ≤ k') :
    (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ) ≤
      ((k' : ℝ) + 1) / ((N : ℝ) - ((k' : ℝ) + 1) + 1) := by
  have hmono : ∀ d, i + d ≤ k' → N.choose i ≤ N.choose (i + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have h1 : N.choose i ≤ N.choose k' := by
    have := hmono (k' - i) (by omega)
    rwa [show i + (k' - i) = k' by omega] at this
  have h2 := Nat.choose_succ_right_eq N k'
  have hk'N : k' ≤ N := by omega
  have hP : (0 : ℝ) < N.choose (k' + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hNR : 4 * ((k' : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have e : (N : ℝ) - ((k' : ℝ) + 1) + 1 = (N : ℝ) - k' := by ring
  have hd : (0 : ℝ) < (N : ℝ) - k' := by linarith
  have h2R : (N.choose (k' + 1) : ℝ) * ((k' : ℝ) + 1) = (N.choose k' : ℝ) * ((N : ℝ) - k') := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast [Nat.cast_sub hk'N] at this
    exact this
  have h1R : (N.choose i : ℝ) ≤ N.choose k' := by exact_mod_cast h1
  rw [e, div_le_div_iff₀ hP hd]
  have h3 : (N.choose i : ℝ) * ((N : ℝ) - k') ≤ N.choose k' * ((N : ℝ) - k') :=
    mul_le_mul_of_nonneg_right h1R hd.le
  linarith

private lemma arith_finalC (n x : ℝ) (hx : 1 ≤ x) (hn : 4 * x ≤ n) :
    (1 / 2 - 2 * x / n) * Real.sqrt n ≤
      Real.sqrt (n - 2 * x) / 2 * (1 - x / (n - x + 1)) := by
  have hn0 : 0 < n := by linarith
  have hd : 0 < n - x + 1 := by linarith
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hM : 0 ≤ n - 2 * x := by linarith
  have ht0 : 0 ≤ Real.sqrt (n - 2 * x) := Real.sqrt_nonneg _
  have hts : Real.sqrt (n - 2 * x) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have ht2 : Real.sqrt (n - 2 * x) * Real.sqrt (n - 2 * x) = n - 2 * x := Real.mul_self_sqrt hM
  have hT : (n - 2 * x) / n * Real.sqrt n ≤ Real.sqrt (n - 2 * x) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    have e : Real.sqrt (n - 2 * x) * n - (n - 2 * x) * Real.sqrt n =
        Real.sqrt (n - 2 * x) * Real.sqrt n * (Real.sqrt n - Real.sqrt (n - 2 * x)) := by
      linear_combination (-Real.sqrt (n - 2 * x)) * hs2 + Real.sqrt n * ht2
    have : 0 ≤ Real.sqrt (n - 2 * x) * Real.sqrt n * (Real.sqrt n - Real.sqrt (n - 2 * x)) :=
      mul_nonneg (mul_nonneg ht0 hs0.le) (sub_nonneg.2 hts)
    linarith
  have hq : 0 ≤ 1 - x / (n - x + 1) := by
    rw [sub_nonneg, div_le_one hd]; linarith
  have hcoef : (1 / 2 - 2 * x / n) ≤ (1 / 2) * ((n - 2 * x) / n) * (1 - x / (n - x + 1)) := by
    rw [← sub_nonneg]
    have e : (1 / 2) * ((n - 2 * x) / n) * (1 - x / (n - x + 1)) - (1 / 2 - 2 * x / n) =
        (n * x + 2 * x) / (2 * n * (n - x + 1)) := by
      field_simp [hn0.ne', hd.ne']; ring
    rw [e]
    apply div_nonneg
    · have := mul_pos hn0 (by linarith : 0 < x); linarith
    · exact (mul_pos (mul_pos two_pos hn0) hd).le
  calc (1 / 2 - 2 * x / n) * Real.sqrt n
      ≤ ((1 / 2) * ((n - 2 * x) / n) * (1 - x / (n - x + 1))) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hcoef hs0.le
    _ = (1 / 2) * ((n - 2 * x) / n * Real.sqrt n) * (1 - x / (n - x + 1)) := by ring
    _ ≤ (1 / 2) * Real.sqrt (n - 2 * x) * (1 - x / (n - x + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ hq
        exact mul_le_mul_of_nonneg_left hT (by norm_num)
    _ = Real.sqrt (n - 2 * x) / 2 * (1 - x / (n - x + 1)) := by ring

/-- Uniform finite-`N` lower bound on `FLC N (k - 1) c` for any nonnegative weight sequence `c`. -/
theorem FLC_lower (N k : ℕ) (c : ℕ → ℝ) (hk : 1 ≤ k) (hN : 4 * k ≤ N)
    (hc : ∀ i < k, 0 ≤ c i) :
    (1 - 4 * (k : ℝ) / N) *
      (∑ i ∈ Finset.range k, c i / (2 * Real.sqrt ((k : ℝ) - i))) * Real.sqrt (N : ℝ) ≤
      FLC N (k - 1) c := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hc_cast : (((k' + 1 : ℕ)) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
  rw [hc_cast, Nat.add_sub_cancel]
  have hNR : 4 * ((k' : ℝ) + 1) ≤ N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have hx : (1 : ℝ) ≤ (k' : ℝ) + 1 := by linarith
  have hF := arith_finalC (N : ℝ) ((k' : ℝ) + 1) hx hNR
  have hq : 0 ≤ 1 - ((k' : ℝ) + 1) / ((N : ℝ) - ((k' : ℝ) + 1) + 1) := by
    have hd : 0 < (N : ℝ) - ((k' : ℝ) + 1) + 1 := by linarith
    rw [sub_nonneg, div_le_one hd]; linarith
  have hterm : ∀ i ∈ Finset.range (k' + 1),
      (1 - 4 * ((k' : ℝ) + 1) / N) * (c i / (2 * Real.sqrt ((k' : ℝ) + 1 - i))) * Real.sqrt (N : ℝ) ≤
        jdeltaC N k' c i * (1 - (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ)) := by
    intro i hi
    have hi' : i ≤ k' := by have := Finset.mem_range.mp hi; omega
    have hiR : (i : ℝ) ≤ k' := by exact_mod_cast hi'
    have hu : 0 < (k' : ℝ) + 1 - i := by linarith
    have hsu : 0 < Real.sqrt ((k' : ℝ) + 1 - i) := Real.sqrt_pos.2 hu
    have hci : 0 ≤ c i := hc i (Finset.mem_range.mp hi)
    have hA := jdelta_lowerC N k' i hN hi'
    have hB : 1 - ((k' : ℝ) + 1) / ((N : ℝ) - ((k' : ℝ) + 1) + 1) ≤
        1 - (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ) := by
      linarith [choose_ratioC N k' i hN hi']
    have hjd_nn : 0 ≤ jdelta N k' i := by
      unfold jdelta; apply div_nonneg; · linarith
      · positivity
    have hbase :
        ((1 / 2 - 2 * ((k' : ℝ) + 1) / N) * Real.sqrt (N : ℝ)) * (1 / Real.sqrt ((k' : ℝ) + 1 - i)) ≤
          jdelta N k' i * (1 - (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ)) := by
      calc ((1 / 2 - 2 * ((k' : ℝ) + 1) / N) * Real.sqrt (N : ℝ)) * (1 / Real.sqrt ((k' : ℝ) + 1 - i))
          ≤ (Real.sqrt ((N : ℝ) - 2 * ((k' : ℝ) + 1)) / 2 *
              (1 - ((k' : ℝ) + 1) / ((N : ℝ) - ((k' : ℝ) + 1) + 1))) *
              (1 / Real.sqrt ((k' : ℝ) + 1 - i)) :=
            mul_le_mul_of_nonneg_right hF (by positivity)
        _ = (Real.sqrt ((N : ℝ) - 2 * ((k' : ℝ) + 1)) / (2 * Real.sqrt ((k' : ℝ) + 1 - i))) *
              (1 - ((k' : ℝ) + 1) / ((N : ℝ) - ((k' : ℝ) + 1) + 1)) := by
            field_simp [hsu.ne']
        _ ≤ jdelta N k' i * (1 - (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ)) :=
            mul_le_mul hA hB hq hjd_nn
    have hmul := mul_le_mul_of_nonneg_left hbase hci
    unfold jdeltaC
    calc (1 - 4 * ((k' : ℝ) + 1) / N) * (c i / (2 * Real.sqrt ((k' : ℝ) + 1 - i))) * Real.sqrt (N : ℝ)
        = c i * (((1 / 2 - 2 * ((k' : ℝ) + 1) / N) * Real.sqrt (N : ℝ)) *
            (1 / Real.sqrt ((k' : ℝ) + 1 - i))) := by
          field_simp [hsu.ne']; ring
      _ ≤ c i * (jdelta N k' i * (1 - (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ))) := hmul
      _ = (c i * jdelta N k' i) * (1 - (N.choose i : ℝ) / (N.choose (k' + 1) : ℝ)) := by ring
  unfold FLC
  calc (1 - 4 * ((k' : ℝ) + 1) / N) *
        (∑ i ∈ Finset.range (k' + 1), c i / (2 * Real.sqrt ((k' : ℝ) + 1 - i))) * Real.sqrt (N : ℝ)
      = ∑ i ∈ Finset.range (k' + 1),
          (1 - 4 * ((k' : ℝ) + 1) / N) * (c i / (2 * Real.sqrt ((k' : ℝ) + 1 - i))) * Real.sqrt (N : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum hterm

/-! ### 2. Elementary inner-product helpers & abstract 25-line perturbation lemma `proj_ip_approx` -/

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dot_mulVec_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma abs_dot_le_sqrt {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
  have hxx : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have hyy : 0 ≤ y ⬝ᵥ y := dot_self_nonneg y
  have h1 : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, sq] using hcs
  have h2 : |x ⬝ᵥ y| ^ 2 ≤ (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hxx, Real.sq_sqrt hyy]
    exact h1
  nlinarith [abs_nonneg (x ⬝ᵥ y), mul_nonneg (Real.sqrt_nonneg (x ⬝ᵥ x)) (Real.sqrt_nonneg (y ⬝ᵥ y))]

private lemma sum_sqrt_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j) :
    ∑ j ∈ s, Real.sqrt (a j) * Real.sqrt (b j) ≤
      Real.sqrt (∑ j ∈ s, a j) * Real.sqrt (∑ j ∈ s, b j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (a j)) (fun j => Real.sqrt (b j))
  have ha_sq : ∑ j ∈ s, (Real.sqrt (a j)) ^ 2 = ∑ j ∈ s, a j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (ha j hj)
  have hb_sq : ∑ j ∈ s, (Real.sqrt (b j)) ^ 2 = ∑ j ∈ s, b j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hb j hj)
  rw [ha_sq, hb_sq] at hcs
  have hS1 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha
  have hS2 : 0 ≤ ∑ j ∈ s, b j := Finset.sum_nonneg hb
  have hsum_nn : 0 ≤ ∑ j ∈ s, Real.sqrt (a j) * Real.sqrt (b j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : (∑ j ∈ s, Real.sqrt (a j) * Real.sqrt (b j)) ^ 2 ≤
      (Real.sqrt (∑ j ∈ s, a j) * Real.sqrt (∑ j ∈ s, b j)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS1, Real.sq_sqrt hS2]
    exact hcs
  nlinarith [hsum_nn, mul_nonneg (Real.sqrt_nonneg (∑ j ∈ s, a j)) (Real.sqrt_nonneg (∑ j ∈ s, b j))]

/-- Abstract orthogonal-idempotent inner-product perturbation lemma:
given a symmetric matrix `A` with distinct annihilating roots `lam` on `s`, Lagrange projectors
`Q j = lagrangeProj A s lam j`, and `P = ∑ j ∈ s, w j • Q j`, if `x ⬝ᵥ x' = 0` and
`A *ᵥ x = d • x + r`, `A *ᵥ x' = d' • x' + r'` with spectral separation `g > 0` away from
`j₀ ≠ j₁` and `|w i - w j| ≤ W`, then
  `|x ⬝ᵥ (P *ᵥ x') - ((w j₀ - w j₁) / (lam j₀ - d')) * (x ⬝ᵥ r')| ≤ 2 * W * √(r ⬝ᵥ r) * √(r' ⬝ᵥ r') / g^2`. -/
theorem proj_ip_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hAsymm : Aᵀ = A)
    (s : Finset ℕ) (lam w : ℕ → ℝ)
    (hinj : Set.InjOn lam s)
    (hann : aeval A (∏ j ∈ s, (X - C (lam j))) = 0)
    (x x' r r' : ι → ℝ) (d d' g W : ℝ)
    (j₀ j₁ : ℕ) (hj₀ : j₀ ∈ s) (hj₁ : j₁ ∈ s) (hjne : j₀ ≠ j₁)
    (horth : x ⬝ᵥ x' = 0)
    (hAx : A *ᵥ x = d • x + r) (hAx' : A *ᵥ x' = d' • x' + r')
    (hg : 0 < g)
    (hgap : ∀ j ∈ s, j ≠ j₀ → g ≤ |lam j - d|)
    (hgap' : ∀ j ∈ s, j ≠ j₁ → g ≤ |lam j - d'|)
    (hW0 : 0 ≤ W) (hW : ∀ i ∈ s, ∀ j ∈ s, |w i - w j| ≤ W) :
    let Q := lagrangeProj A s lam
    let P := ∑ j ∈ s, w j • Q j
    |x ⬝ᵥ (P *ᵥ x') - ((w j₀ - w j₁) / (lam j₀ - d')) * (x ⬝ᵥ r')| ≤
      2 * W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := by
  intro Q P
  have hQsymm : ∀ j, (Q j)ᵀ = Q j := fun j => lagrangeProj_symm A hAsymm s lam j
  have hQid : ∀ j ∈ s, Q j * Q j = Q j := fun j hj => lagrangeProj_mul_self A s lam hinj hann hj
  have hQsum : ∑ j ∈ s, Q j = 1 := lagrangeProj_sum A s lam hinj hann
  have hQA : ∀ j ∈ s, A * Q j = lam j • Q j := fun j hj => lagrangeProj_mul_A A s lam hinj hann hj
  have hQdot : ∀ j ∈ s, ∀ u v : ι → ℝ, (Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ v) = u ⬝ᵥ (Q j *ᵥ v) := by
    intro j hj u v
    calc (Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ v)
        = ((Q j)ᵀ *ᵥ u) ⬝ᵥ (Q j *ᵥ v) := by rw [hQsymm j]
      _ = u ⬝ᵥ (Q j *ᵥ (Q j *ᵥ v)) := (dot_mulVec_transpose (Q j) u (Q j *ᵥ v)).symm
      _ = u ⬝ᵥ ((Q j * Q j) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ (Q j *ᵥ v) := by rw [hQid j hj]
  have hQcomplete : ∀ u v : ι → ℝ, u ⬝ᵥ v = ∑ j ∈ s, (Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ v) := by
    intro u v
    calc u ⬝ᵥ v = u ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ v) := by rw [Matrix.one_mulVec]
      _ = u ⬝ᵥ ((∑ j ∈ s, Q j) *ᵥ v) := by rw [← hQsum]
      _ = u ⬝ᵥ (∑ j ∈ s, Q j *ᵥ v) := by rw [Matrix.sum_mulVec]
      _ = ∑ j ∈ s, u ⬝ᵥ (Q j *ᵥ v) := dotProduct_sum u _ _
      _ = ∑ j ∈ s, (Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ v) := Finset.sum_congr rfl fun j hj => (hQdot j hj u v).symm
  have hQres : ∀ (u res : ι → ℝ) (dd : ℝ), A *ᵥ u = dd • u + res →
      ∀ j ∈ s, (lam j - dd) • (Q j *ᵥ u) = Q j *ᵥ res := by
    intro u res dd hAu j hj
    have hQA' : Q j * A = lam j • Q j := by
      have h := congrArg Matrix.transpose (hQA j hj)
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hAsymm, hQsymm j] at h
      exact h
    have h1 : Q j *ᵥ (A *ᵥ u) = lam j • (Q j *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hQA', Matrix.smul_mulVec]
    have h2 : Q j *ᵥ (A *ᵥ u) = dd • (Q j *ᵥ u) + Q j *ᵥ res := by
      rw [hAu, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [sub_smul]
    ext i
    have hi := congrFun (h1.symm.trans h2) i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    linarith
  have hQtail : ∀ (u res : ι → ℝ) (dd : ℝ) (t : Finset ℕ),
      t ⊆ s → A *ᵥ u = dd • u + res → (∀ j ∈ t, g ≤ |lam j - dd|) →
      ∑ j ∈ t, (Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ u) ≤ (res ⬝ᵥ res) / g ^ 2 := by
    intro u res dd t hts hAu hgt
    rw [le_div_iff₀ (sq_pos_of_pos hg)]
    calc (∑ j ∈ t, (Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ u)) * g ^ 2
        = ∑ j ∈ t, g ^ 2 * ((Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ u)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ∑ j ∈ t, (lam j - dd) ^ 2 * ((Q j *ᵥ u) ⬝ᵥ (Q j *ᵥ u)) := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg _)
            rw [← sq_abs (lam j - dd)]
            exact pow_le_pow_left₀ hg.le (hgt j hj) 2
      _ = ∑ j ∈ t, (Q j *ᵥ res) ⬝ᵥ (Q j *ᵥ res) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← hQres u res dd hAu j (hts hj), smul_dotProduct, dotProduct_smul, smul_eq_mul,
              smul_eq_mul]
            ring
      _ ≤ ∑ j ∈ s, (Q j *ᵥ res) ⬝ᵥ (Q j *ᵥ res) :=
            Finset.sum_le_sum_of_subset_of_nonneg hts fun j _ _ => dot_self_nonneg _
      _ = res ⬝ᵥ res := (hQcomplete res res).symm
  -- Expand x ⬝ᵥ (P *ᵥ x') and subtract w j₁ * (x ⬝ᵥ x') = 0
  have hPexp : x ⬝ᵥ (P *ᵥ x') = ∑ j ∈ s, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x')) := by
    have h1 : x ⬝ᵥ (P *ᵥ x') = ∑ j ∈ s, w j * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x')) := by
      simp only [P, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [hQdot j hj]
    have h0 : ∑ j ∈ s, w j₁ * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x')) = 0 := by
      rw [← Finset.mul_sum, ← hQcomplete x x', horth, mul_zero]
    calc x ⬝ᵥ (P *ᵥ x')
        = (∑ j ∈ s, w j * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))) -
            (∑ j ∈ s, w j₁ * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))) := by rw [h1, h0, sub_zero]
      _ = ∑ j ∈ s, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x')) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
  -- Peel off j₀ and j₁ (j₁ contributes 0!)
  set sRest := (s.erase j₀).erase j₁ with hsRest
  have hsplit :
      x ⬝ᵥ (P *ᵥ x') =
        (w j₀ - w j₁) * ((Q j₀ *ᵥ x) ⬝ᵥ (Q j₀ *ᵥ x')) +
        ∑ j ∈ sRest, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x')) := by
    rw [hPexp, ← Finset.add_sum_erase s _ hj₀]
    congr 1
    have hj₁_in : j₁ ∈ s.erase j₀ := Finset.mem_erase.mpr ⟨hjne.symm, hj₁⟩
    rw [← Finset.add_sum_erase (s.erase j₀) _ hj₁_in]
    simp [sRest]
  -- Rewrite (Q j₀ *ᵥ x) ⬝ᵥ (Q j₀ *ᵥ x') using Q j₀ *ᵥ r' = (lam j₀ - d') • (Q j₀ *ᵥ x')
  have hgap0 : g ≤ |lam j₀ - d'| := hgap' j₀ hj₀ hjne
  have hden_ne : lam j₀ - d' ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hgap0; linarith
  have hj₀_eq :
      (Q j₀ *ᵥ x) ⬝ᵥ (Q j₀ *ᵥ x') =
        (x ⬝ᵥ r' - ∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')) / (lam j₀ - d') := by
    have h1 : (Q j₀ *ᵥ x) ⬝ᵥ (Q j₀ *ᵥ r') =
        (lam j₀ - d') * ((Q j₀ *ᵥ x) ⬝ᵥ (Q j₀ *ᵥ x')) := by
      rw [← hQres x' r' d' hAx' j₀ hj₀, dotProduct_smul, smul_eq_mul]
    have h2 : x ⬝ᵥ r' = (Q j₀ *ᵥ x) ⬝ᵥ (Q j₀ *ᵥ r') +
        ∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r') := by
      rw [hQcomplete x r', ← Finset.add_sum_erase s _ hj₀]
    rw [eq_div_iff hden_ne]
    linarith
  have hdiff :
      x ⬝ᵥ (P *ᵥ x') - ((w j₀ - w j₁) / (lam j₀ - d')) * (x ⬝ᵥ r') =
        -((w j₀ - w j₁) / (lam j₀ - d')) * (∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')) +
        ∑ j ∈ sRest, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x')) := by
    rw [hsplit, hj₀_eq]; ring
  -- Bound both error sums via Cauchy–Schwarz + Pythagoras
  have htail_x_e : ∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x) ≤ (r ⬝ᵥ r) / g ^ 2 :=
    hQtail x r d (s.erase j₀) (Finset.erase_subset _ _) hAx fun j hj =>
      hgap j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have htail_r'_e : ∑ j ∈ s.erase j₀, (Q j *ᵥ r') ⬝ᵥ (Q j *ᵥ r') ≤ r' ⬝ᵥ r' := by
    calc ∑ j ∈ s.erase j₀, (Q j *ᵥ r') ⬝ᵥ (Q j *ᵥ r')
        ≤ ∑ j ∈ s, (Q j *ᵥ r') ⬝ᵥ (Q j *ᵥ r') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => dot_self_nonneg _
      _ = r' ⬝ᵥ r' := (hQcomplete r' r').symm
  have hE1 :
      |-((w j₀ - w j₁) / (lam j₀ - d')) * (∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r'))| ≤
        W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := by
    rw [abs_mul, abs_neg, abs_div]
    have hcoeff : |w j₀ - w j₁| / |lam j₀ - d'| ≤ W / g := by
      calc |w j₀ - w j₁| / |lam j₀ - d'|
          ≤ W / |lam j₀ - d'| := div_le_div_of_nonneg_right (hW j₀ hj₀ j₁ hj₁) (abs_nonneg _)
        _ ≤ W / g := div_le_div_of_nonneg_left hW0 hg hgap0
    have hsum1 : |∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')| ≤
        Real.sqrt ((r ⬝ᵥ r) / g ^ 2) * Real.sqrt (r' ⬝ᵥ r') := by
      calc |∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')|
          ≤ ∑ j ∈ s.erase j₀, |(Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ s.erase j₀, Real.sqrt ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x)) *
              Real.sqrt ((Q j *ᵥ r') ⬝ᵥ (Q j *ᵥ r')) :=
            Finset.sum_le_sum fun j _ => abs_dot_le_sqrt _ _
        _ ≤ Real.sqrt (∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x)) *
              Real.sqrt (∑ j ∈ s.erase j₀, (Q j *ᵥ r') ⬝ᵥ (Q j *ᵥ r')) :=
            sum_sqrt_mul_le _ _ _ (fun _ _ => dot_self_nonneg _) (fun _ _ => dot_self_nonneg _)
        _ ≤ Real.sqrt ((r ⬝ᵥ r) / g ^ 2) * Real.sqrt (r' ⬝ᵥ r') :=
            mul_le_mul (Real.sqrt_le_sqrt htail_x_e) (Real.sqrt_le_sqrt htail_r'_e)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqg : Real.sqrt ((r ⬝ᵥ r) / g ^ 2) = Real.sqrt (r ⬝ᵥ r) / g := by
      rw [Real.sqrt_div (dot_self_nonneg r), Real.sqrt_sq hg.le]
    rw [hsqg] at hsum1
    calc (|w j₀ - w j₁| / |lam j₀ - d'|) * |∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')|
        ≤ (W / g) * (Real.sqrt (r ⬝ᵥ r) / g * Real.sqrt (r' ⬝ᵥ r')) :=
          mul_le_mul hcoeff hsum1 (abs_nonneg _) (div_nonneg hW0 hg.le)
      _ = W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := by ring
  have hRest_sub : sRest ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have htail_x_r : ∑ j ∈ sRest, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x) ≤ (r ⬝ᵥ r) / g ^ 2 :=
    hQtail x r d sRest hRest_sub hAx fun j hj =>
      hgap j (hRest_sub hj) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
  have htail_x'_r : ∑ j ∈ sRest, (Q j *ᵥ x') ⬝ᵥ (Q j *ᵥ x') ≤ (r' ⬝ᵥ r') / g ^ 2 :=
    hQtail x' r' d' sRest hRest_sub hAx' fun j hj =>
      hgap' j (hRest_sub hj) (Finset.ne_of_mem_erase hj)
  have hE2 :
      |∑ j ∈ sRest, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))| ≤
        W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := by
    have hsq1 : Real.sqrt ((r ⬝ᵥ r) / g ^ 2) = Real.sqrt (r ⬝ᵥ r) / g := by
      rw [Real.sqrt_div (dot_self_nonneg r), Real.sqrt_sq hg.le]
    have hsq2 : Real.sqrt ((r' ⬝ᵥ r') / g ^ 2) = Real.sqrt (r' ⬝ᵥ r') / g := by
      rw [Real.sqrt_div (dot_self_nonneg r'), Real.sqrt_sq hg.le]
    calc |∑ j ∈ sRest, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))|
        ≤ ∑ j ∈ sRest, |(w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ sRest, W * (Real.sqrt ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x)) *
            Real.sqrt ((Q j *ᵥ x') ⬝ᵥ (Q j *ᵥ x'))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul]
          exact mul_le_mul (hW j (hRest_sub hj) j₁ hj₁) (abs_dot_le_sqrt _ _) (abs_nonneg _) hW0
      _ = W * ∑ j ∈ sRest, Real.sqrt ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x)) *
            Real.sqrt ((Q j *ᵥ x') ⬝ᵥ (Q j *ᵥ x')) := (Finset.mul_sum _ _ _).symm
      _ ≤ W * (Real.sqrt (∑ j ∈ sRest, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x)) *
            Real.sqrt (∑ j ∈ sRest, (Q j *ᵥ x') ⬝ᵥ (Q j *ᵥ x'))) :=
          mul_le_mul_of_nonneg_left
            (sum_sqrt_mul_le _ _ _ (fun _ _ => dot_self_nonneg _) (fun _ _ => dot_self_nonneg _)) hW0
      _ ≤ W * (Real.sqrt ((r ⬝ᵥ r) / g ^ 2) * Real.sqrt ((r' ⬝ᵥ r') / g ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt htail_x_r) (Real.sqrt_le_sqrt htail_x'_r)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hW0
      _ = W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := by rw [hsq1, hsq2]; ring
  rw [hdiff]
  calc |-((w j₀ - w j₁) / (lam j₀ - d')) * (∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r')) +
          ∑ j ∈ sRest, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))|
      ≤ |-((w j₀ - w j₁) / (lam j₀ - d')) * (∑ j ∈ s.erase j₀, (Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ r'))| +
          |∑ j ∈ sRest, (w j - w j₁) * ((Q j *ᵥ x) ⬝ᵥ (Q j *ᵥ x'))| := abs_add_le _ _
    _ ≤ W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 +
          W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := add_le_add hE1 hE2
    _ = 2 * W * Real.sqrt (r ⬝ᵥ r) * Real.sqrt (r' ⬝ᵥ r') / g ^ 2 := by ring

/-! ### 3. Johnson annihilator, residual decomposition, gap & norm bounds -/

private theorem johnson_symmG {α : Type*} [DecidableEq α] (r : ℕ) :
    (johnson α r)ᵀ = johnson α r := by
  ext S S'; rw [Matrix.transpose_apply, johnson_apply, johnson_apply, Finset.inter_comm]

private theorem johnson_annihG (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) :
    aeval (johnson α (k + 1))
      (∏ j ∈ Finset.range (k + 2), (X - C (jlam (Fintype.card α) k j))) = 0 := by
  have hcomm : ∀ r : ℕ, R (up α) r = L (up α) r +
      (((Fintype.card α : ℕ) : ℝ) - 2 * (r : ℝ)) • 1 := by
    intro r
    cases r with
    | zero =>
      have h := down_up_zero α
      show (up α 0)ᵀ * up α 0 = 0 + _
      rw [h]; simp
    | succ r =>
      have h := up_down_comm α r
      show (up α (r + 1))ᵀ * up α (r + 1) = up α r * (up α r)ᵀ + _
      rw [show (((Fintype.card α : ℕ) : ℝ) - 2 * ((r + 1 : ℕ) : ℝ)) =
        (Fintype.card α : ℝ) - 2 * ((r : ℝ) + 1) by push_cast; ring]
      exact sub_eq_iff_eq_add'.mp h
  have hannL := annih_L (Lv := lev α) (up α) (Fintype.card α : ℝ) hcomm (k + 1)
  have hA : aeval (L (up α) (k + 1)) (X - C ((k : ℝ) + 1)) = johnson α (k + 1) := by
    show aeval (up α k * (up α k)ᵀ) _ = _
    rw [johnson_eq α k, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [← hA, ← Polynomial.aeval_comp]
  have hcomp :
      (∏ j ∈ Finset.range (k + 2), (X - C (jlam (Fintype.card α) k j))).comp
        (X - C ((k : ℝ) + 1)) =
      ∏ j ∈ Finset.range (k + 2), (X - C (e (Fintype.card α : ℝ) (k + 1) j)) := by
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hev : (k : ℝ) + 1 + jlam (Fintype.card α) k j = e (Fintype.card α : ℝ) (k + 1) j := by
      unfold e jlam; push_cast; ring
    rw [sub_sub, ← map_add, hev]
  rw [hcomp]
  exact hannL

/-- Diagonal eigenvalue shift `d_{b, t}` of `upR * upRᵀ - K • 1` on `gradeG K t ∩ Pi b`. -/
noncomputable def dBT (N s K b t : ℕ) : ℝ :=
  (((K - t : ℕ) : ℝ) - (b : ℝ)) * (((N - s : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ)) - (K : ℝ)

/-- Off-`upR * upRᵀ` perturbation operator `upB * upBᵀ + upB * upRᵀ + upR * upBᵀ`. -/
noncomputable def remOp (α : Type*) [Fintype α] [DecidableEq α] (B : Finset α) (k : ℕ) :
    Matrix (lev α (k + 1)) (lev α (k + 1)) ℝ :=
  upB α B k * (upB α B k)ᵀ + upB α B k * (upR α B k)ᵀ + upR α B k * (upB α B k)ᵀ

private lemma johnson_mulVec_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (k t b : ℕ) (ht : t ≤ k + 1) (x : lev α (k + 1) → ℝ)
    (hxG : gradeG α B (k + 1) t *ᵥ x = x)
    (hxL : LapR α B (k + 1) *ᵥ x = betaR (Fintype.card α - B.card) b • x) :
    johnson α (k + 1) *ᵥ x = dBT (Fintype.card α) B.card (k + 1) b t • x + remOp α B k *ᵥ x := by
  have hsplit : johnson α (k + 1) =
      (upR α B k * (upR α B k)ᵀ - ((k : ℝ) + 1) • (1 : Matrix (lev α (k + 1)) (lev α (k + 1)) ℝ)) +
        remOp α B k := by
    rw [johnson_split_BR B k]; unfold remOp; abel
  rw [hsplit, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    upR_upRT_mulVec_of_grade_lap B k t b ht x hxG hxL, ← sub_smul]
  congr 2
  unfold dBT; push_cast; ring

private lemma jlam_sub_dBT (N s k b t : ℕ) (hs : s ≤ N) (ht : t ≤ k + 1) :
    jlam N k (b + t) - dBT N s (k + 1) b t =
      (((k : ℝ) + 1 - b - t) * ((s : ℝ) - 2 * t)) := by
  unfold jlam dBT
  have h1 : ((k + 1 - t : ℕ) : ℝ) = (k : ℝ) + 1 - t := by
    rw [Nat.cast_sub ht]; push_cast; ring
  have h2 : ((N - s : ℕ) : ℝ) = (N : ℝ) - s := Nat.cast_sub hs
  rw [h1, h2]; push_cast; ring

private lemma nat_bound_from_N {N m k : ℕ} (hN : 2 * (m + 2) * (k + 1) + 2 ≤ N) :
    2 * m + 4 * (k + 1) + 2 ≤ N := by
  nlinarith

private lemma gap_dBT_lower (N m s k b t j : ℕ) (hsm : s ≤ m) (hbt : b + t ≤ k + 1)
    (hts : t ≤ s) (hj : j < k + 2) (hne : j ≠ b + t)
    (hN : 2 * (m + 2) * (k + 1) + 2 ≤ N) :
    (N : ℝ) / 2 ≤ |jlam N k j - dBT N s (k + 1) b t| := by
  have hNlin := nat_bound_from_N hN
  have h1 : |jlam N k (b + t) - dBT N s (k + 1) b t| ≤ ((k : ℝ) + 1) * (m : ℝ) := by
    rw [jlam_sub_dBT N s k b t (by omega) (by omega), abs_mul]
    have hK0 : 0 ≤ (k : ℝ) + 1 - b - t := by
      have : (b : ℝ) + t ≤ (k : ℝ) + 1 := by exact_mod_cast hbt
      linarith
    have hKle : (k : ℝ) + 1 - b - t ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (b : ℝ) + t := by positivity
      linarith
    have hs_abs : |(s : ℝ) - 2 * t| ≤ (m : ℝ) := by
      have htsR : (t : ℝ) ≤ s := by exact_mod_cast hts
      have hsmR : (s : ℝ) ≤ m := by exact_mod_cast hsm
      rw [abs_le]; constructor <;> linarith
    rw [abs_of_nonneg hK0]
    exact mul_le_mul hKle hs_abs (abs_nonneg _) (by positivity)
  have h2 : (N : ℝ) - 2 * ((k : ℝ) + 1) ≤ |jlam N k j - jlam N k (b + t)| := by
    rw [jlam_sub N k j (b + t), abs_mul]
    have hge1 : (1 : ℝ) ≤ |((b + t : ℕ) : ℝ) - (j : ℝ)| := by
      by_cases hlt : j < b + t
      · have : (j : ℝ) + 1 ≤ ((b + t : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hgt : b + t < j := by omega
        have : ((b + t : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; linarith
    have hfac : (N : ℝ) - 2 * ((k : ℝ) + 1) ≤ (N : ℝ) - (j : ℝ) - ((b + t : ℕ) : ℝ) + 1 := by
      have hsum : (j : ℝ) + ((b + t : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
        exact_mod_cast (by omega : j + (b + t) ≤ 2 * (k + 1))
      linarith
    have hNR : 2 * ((m : ℝ) + 2) * ((k : ℝ) + 1) + 2 ≤ N := by exact_mod_cast hN
    have hfac0 : 0 ≤ (N : ℝ) - 2 * ((k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) := by positivity
      linarith
    have hfac_abs : |(N : ℝ) - (j : ℝ) - ((b + t : ℕ) : ℝ) + 1| =
        (N : ℝ) - (j : ℝ) - ((b + t : ℕ) : ℝ) + 1 := abs_of_nonneg (by linarith)
    rw [hfac_abs]
    calc (N : ℝ) - 2 * ((k : ℝ) + 1)
        = 1 * ((N : ℝ) - 2 * ((k : ℝ) + 1)) := (one_mul _).symm
      _ ≤ |((b + t : ℕ) : ℝ) - (j : ℝ)| * ((N : ℝ) - (j : ℝ) - ((b + t : ℕ) : ℝ) + 1) :=
          mul_le_mul hge1 hfac hfac0 (by positivity)
  have htri : |jlam N k j - jlam N k (b + t)| - |jlam N k (b + t) - dBT N s (k + 1) b t| ≤
      |jlam N k j - dBT N s (k + 1) b t| := by
    have h := abs_sub_abs_le_abs_sub (jlam N k j - jlam N k (b + t))
      (dBT N s (k + 1) b t - jlam N k (b + t))
    have heq : (jlam N k j - jlam N k (b + t)) - (dBT N s (k + 1) b t - jlam N k (b + t)) =
        jlam N k j - dBT N s (k + 1) b t := by ring
    rw [heq, abs_sub_comm (dBT N s (k + 1) b t)] at h
    exact h
  have hNR : 2 * ((m : ℝ) + 2) * ((k : ℝ) + 1) + 2 ≤ N := by exact_mod_cast hN
  nlinarith

private lemma upR_nonneg {α : Type*} [DecidableEq α] (B : Finset α) (r : ℕ)
    (S : lev α (r + 1)) (T : lev α r) : 0 ≤ upR α B r S T := by
  unfold upR; split_ifs <;> norm_num

private lemma upR_mulVec_sq_le_coarse {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (r : ℕ) (y : lev α r → ℝ) :
    (upR α B r *ᵥ y) ⬝ᵥ (upR α B r *ᵥ y) ≤
      ((r : ℝ) + 1) * (Fintype.card α : ℝ) * (y ⬝ᵥ y) := by
  refine nonneg_mat_mulVec_sq_le (upR α B r) (upR_nonneg B r) ((r : ℝ) + 1) (Fintype.card α : ℝ)
    ?_ ?_ (by positivity) y
  · intro S
    have hle : ∑ T : lev α r, upR α B r S T ≤ ∑ T : lev α r, up α r S T := by
      refine Finset.sum_le_sum fun T _ => ?_
      rw [up_eq_upB_add_upR B r, Matrix.add_apply]
      have : 0 ≤ upB α B r S T := by unfold upB; split_ifs <;> norm_num
      linarith
    have hrow : ∑ T : lev α r, up α r S T = (r : ℝ) + 1 := by
      have e0 : ∑ T : lev α r, up α r S T = ∑ T : lev α r, if T.1 ⊆ S.1 then (1 : ℝ) else 0 := rfl
      have e2 := vsl_iteC (α := α) r (fun T => T ⊆ S.1)
      have hf : ((Finset.univ : Finset (Finset α)).filter (fun T => T.card = r ∧ T ⊆ S.1)) =
          Finset.powersetCard r S.1 := by
        ext T; simp [Finset.mem_powersetCard, and_comm]
      rw [e0, e2, hf, Finset.card_powersetCard, S.2]
      simp [Nat.choose_succ_self_right]
    linarith
  · intro T
    by_cases hr : r ≤ Fintype.card α
    · have hle : ∑ S : lev α (r + 1), upR α B r S T ≤ ∑ S : lev α (r + 1), up α r S T := by
        refine Finset.sum_le_sum fun S _ => ?_
        rw [up_eq_upB_add_upR B r, Matrix.add_apply]
        have : 0 ≤ upB α B r S T := by unfold upB; split_ifs <;> norm_num
        linarith
      have hcol : ∑ S : lev α (r + 1), up α r S T = (Fintype.card α : ℝ) - r := by
        have e0 : ∑ S : lev α (r + 1), up α r S T =
            ∑ S : lev α (r + 1), if T.1 ⊆ S.1 then (1 : ℝ) else 0 := rfl
        have e2 := vsl_iteC (α := α) (r + 1) (fun S => T.1 ⊆ S)
        have hT := T.2
        rw [e0, e2, vsl_superC T.1 (r + 1) (by omega), hT]
        have h1 : r + 1 - r = 1 := by omega
        rw [h1, Nat.choose_one_right, Nat.cast_sub hr]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    · exfalso
      have hT : T.1.card ≤ Fintype.card α := Finset.card_le_univ T.1
      rw [T.2] at hT; omega

private lemma dot_add3_le {ι : Type*} [Fintype ι] (a b c : ι → ℝ) :
    (a + b + c) ⬝ᵥ (a + b + c) ≤ 3 * (a ⬝ᵥ a + b ⬝ᵥ b + c ⬝ᵥ c) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (a i - b i), sq_nonneg (b i - c i), sq_nonneg (c i - a i)]

/-- Coarse uniform `O(√N)` L2 norm bound on `remOp α B k *ᵥ x`. -/
private lemma remOp_mulVec_sq_le {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (m k t b : ℕ) (hsm : B.card ≤ m) (hbt : b + t ≤ k + 1)
    (hN : m + 2 * (k + 1) + 1 ≤ Fintype.card α)
    (x : lev α (k + 1) → ℝ)
    (hxG : gradeG α B (k + 1) t *ᵥ x = x)
    (hxL : LapR α B (k + 1) *ᵥ x = betaR (Fintype.card α - B.card) b • x) :
    (remOp α B k *ᵥ x) ⬝ᵥ (remOp α B k *ᵥ x) ≤
      (9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) * (Fintype.card α : ℝ) * (x ⬝ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have hK1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hN1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card α)
  have htK : (t : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : t ≤ k + 1)
  have hsR : (B.card : ℝ) ≤ m := by exact_mod_cast hsm
  -- Term 1: (upB * upBᵀ) *ᵥ x
  have h1 : ((upB α B k * (upB α B k)ᵀ) *ᵥ x) ⬝ᵥ ((upB α B k * (upB α B k)ᵀ) *ᵥ x) ≤
      (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) := by
    have h := upB_upBT_mulVec_sq_le B k t x hxG
    have hcoeff : ((t : ℝ) * ((B.card : ℝ) + 1)) ^ 2 ≤
        (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) := by
      have ha : (t : ℝ) * ((B.card : ℝ) + 1) ≤ ((k : ℝ) + 1) * ((m : ℝ) + 1) :=
        mul_le_mul htK (by linarith) (by positivity) (by positivity)
      have hsq : ((t : ℝ) * ((B.card : ℝ) + 1)) ^ 2 ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ha 2
      nlinarith [sq_nonneg (((k : ℝ) + 1) * ((m : ℝ) + 1))]
    exact h.trans (mul_le_mul_of_nonneg_right hcoeff hxx)
  -- Term 2: (upB * upRᵀ) *ᵥ x
  have h2 : ((upB α B k * (upR α B k)ᵀ) *ᵥ x) ⬝ᵥ ((upB α B k * (upR α B k)ᵀ) *ᵥ x) ≤
      (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) := by
    rw [← Matrix.mulVec_mulVec]
    have hyG : gradeG α B k t *ᵥ ((upR α B k)ᵀ *ᵥ x) = (upR α B k)ᵀ *ᵥ x := by
      rw [Matrix.mulVec_mulVec, ← upRT_gradeG B k t, ← Matrix.mulVec_mulVec, hxG]
    have hupB := upB_mulVec_sq_le B k t ((upR α B k)ᵀ *ᵥ x) hyG
    have hupRT := upRT_mulVec_sq_eq B k t b (by omega) x hxG hxL
    rw [hupRT] at hupB
    by_cases htk : t = k + 1
    · subst htk
      have hb0 : b = 0 := by omega
      subst hb0
      simp only [Nat.sub_self, Nat.cast_zero, sub_self, zero_mul, mul_zero] at hupB
      exact hupB.trans (by positivity)
    · have hlt : t < k + 1 := by omega
      have h1' : ((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ((m : ℝ) + 1) := by
        have ht1 : ((t + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hlt
        have hsub : ((B.card - t : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
          have : ((B.card - t : ℕ) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (Nat.sub_le B.card t).trans hsm
          linarith
        exact mul_le_mul ht1 hsub (Nat.cast_nonneg _) (by positivity)
      have h2' : ((((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
          (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ))) ≤
          ((k : ℝ) + 1) * (Fintype.card α : ℝ) := by
        have hu : ((k + 1 - t : ℕ) : ℝ) - (b : ℝ) ≤ (k : ℝ) + 1 := by
          have : ((k + 1 - t : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
            exact_mod_cast (by omega : k + 1 - t ≤ k + 1)
          linarith [Nat.cast_nonneg (α := ℝ) b]
        have hu0 : 0 ≤ ((k + 1 - t : ℕ) : ℝ) - (b : ℝ) := by
          have : (b : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ k + 1 - t)
          linarith
        have hM : ((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ) ≤
            (Fintype.card α : ℝ) := by
          have h1'' : ((Fintype.card α - B.card : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := by
            exact_mod_cast Nat.sub_le _ _
          have h2'' : (1 : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1 - t)
          linarith [Nat.cast_nonneg (α := ℝ) b]
        have hM0 : 0 ≤ ((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ) := by
          have : ((k + 1 - t : ℕ) : ℝ) + (b : ℝ) ≤ ((Fintype.card α - B.card : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (k + 1 - t) + b ≤ Fintype.card α - B.card)
          linarith
        exact mul_le_mul hu hM hM0 (by positivity)
      have hnn2 : 0 ≤ (((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
          (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) := by
        have hu0 : 0 ≤ ((k + 1 - t : ℕ) : ℝ) - (b : ℝ) := by
          have : (b : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ k + 1 - t)
          linarith
        have hM0 : 0 ≤ ((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ) := by
          have : ((k + 1 - t : ℕ) : ℝ) + (b : ℝ) ≤ ((Fintype.card α - B.card : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (k + 1 - t) + b ≤ Fintype.card α - B.card)
          linarith
        exact mul_nonneg hu0 hM0
      have hprod :
          (((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ)) *
            ((((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
              (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ))) ≤
          (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) := by
        calc _ ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) * (((k : ℝ) + 1) * (Fintype.card α : ℝ)) :=
              mul_le_mul h1' h2' hnn2 (by positivity)
          _ ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) * ((((k : ℝ) + 1) * ((m : ℝ) + 1)) * (Fintype.card α : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [hm1, hK1, hN1]
          _ = (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) := by ring
      calc (upB α B k *ᵥ ((upR α B k)ᵀ *ᵥ x)) ⬝ᵥ (upB α B k *ᵥ ((upR α B k)ᵀ *ᵥ x))
          ≤ (((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ)) *
              ((((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
                (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
                (x ⬝ᵥ x)) := hupB
        _ = ((((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ)) *
              ((((k + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
                (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((k + 1 - t : ℕ) : ℝ) - (b : ℝ)))) *
              (x ⬝ᵥ x) := by ring
        _ ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right hprod hxx
  -- Term 3: (upR * upBᵀ) *ᵥ x
  have h3 : ((upR α B k * (upB α B k)ᵀ) *ᵥ x) ⬝ᵥ ((upR α B k * (upB α B k)ᵀ) *ᵥ x) ≤
      (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) := by
    cases t with
    | zero =>
      have hz : (upR α B k * (upB α B k)ᵀ) *ᵥ x = 0 := by
        rw [← hxG, Matrix.mulVec_mulVec, Matrix.mul_assoc, upBT_gradeG_zero, Matrix.mul_zero,
          Matrix.zero_mulVec]
      rw [hz, dotProduct_zero]
      positivity
    | succ t' =>
      rw [← Matrix.mulVec_mulVec]
      have hupR := upR_mulVec_sq_le_coarse B k ((upB α B k)ᵀ *ᵥ x)
      have hupBT := upBT_mulVec_sq_le B k t' x hxG
      have ht'1 : ((t' + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : t' + 1 ≤ k + 1)
      have hsub : ((B.card - t' : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
        have : ((B.card - t' : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Nat.sub_le B.card t').trans hsm
        linarith
      have hprod : (((k : ℝ) + 1) * (Fintype.card α : ℝ)) *
          (((t' + 1 : ℕ) : ℝ) * ((B.card - t' : ℕ) : ℝ)) ≤
          (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) := by
        have hB1 : ((t' + 1 : ℕ) : ℝ) * ((B.card - t' : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ((m : ℝ) + 1) :=
          mul_le_mul ht'1 hsub (Nat.cast_nonneg _) (by positivity)
        have hKm : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * ((m : ℝ) + 1) := by nlinarith
        calc (((k : ℝ) + 1) * (Fintype.card α : ℝ)) * (((t' + 1 : ℕ) : ℝ) * ((B.card - t' : ℕ) : ℝ))
            ≤ (((k : ℝ) + 1) * (Fintype.card α : ℝ)) * (((k : ℝ) + 1) * ((m : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hB1 (by positivity)
          _ = ((k : ℝ) + 1) * ((((k : ℝ) + 1) * ((m : ℝ) + 1)) * (Fintype.card α : ℝ)) := by ring
          _ ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) * ((((k : ℝ) + 1) * ((m : ℝ) + 1)) * (Fintype.card α : ℝ)) :=
              mul_le_mul_of_nonneg_right hKm (by positivity)
          _ = (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) := by ring
      calc (upR α B k *ᵥ ((upB α B k)ᵀ *ᵥ x)) ⬝ᵥ (upR α B k *ᵥ ((upB α B k)ᵀ *ᵥ x))
          ≤ ((k : ℝ) + 1) * (Fintype.card α : ℝ) *
              (((upB α B k)ᵀ *ᵥ x) ⬝ᵥ ((upB α B k)ᵀ *ᵥ x)) := hupR
        _ ≤ ((k : ℝ) + 1) * (Fintype.card α : ℝ) *
              ((((t' + 1 : ℕ) : ℝ) * ((B.card - t' : ℕ) : ℝ)) * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left hupBT (by positivity)
        _ = (((k : ℝ) + 1) * (Fintype.card α : ℝ) *
              (((t' + 1 : ℕ) : ℝ) * ((B.card - t' : ℕ) : ℝ))) * (x ⬝ᵥ x) := by ring
        _ ≤ (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right hprod hxx
  -- Combine all 3 terms via dot_add3_le
  unfold remOp
  rw [Matrix.add_mulVec, Matrix.add_mulVec]
  calc _ ≤ 3 * (((upB α B k * (upB α B k)ᵀ) *ᵥ x) ⬝ᵥ ((upB α B k * (upB α B k)ᵀ) *ᵥ x) +
                ((upB α B k * (upR α B k)ᵀ) *ᵥ x) ⬝ᵥ ((upB α B k * (upR α B k)ᵀ) *ᵥ x) +
                ((upR α B k * (upB α B k)ᵀ) *ᵥ x) ⬝ᵥ ((upR α B k * (upB α B k)ᵀ) *ᵥ x)) :=
          dot_add3_le _ _ _
    _ ≤ 3 * ((((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) +
             (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x) +
             (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 * (Fintype.card α : ℝ) * (x ⬝ᵥ x)) := by
          linarith [h1, h2, h3]
    _ = (9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) * (Fintype.card α : ℝ) * (x ⬝ᵥ x) := by ring

private lemma gradeG_dot_zero_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (r t t' : ℕ) (hne : t ≠ t') (x y : lev α r → ℝ)
    (hx : gradeG α B r t *ᵥ x = x) (hy : gradeG α B r t' *ᵥ y = y) :
    x ⬝ᵥ y = 0 := by
  calc x ⬝ᵥ y = (gradeG α B r t *ᵥ x) ⬝ᵥ (gradeG α B r t' *ᵥ y) := by rw [hx, hy]
    _ = ((gradeG α B r t)ᵀ *ᵥ x) ⬝ᵥ (gradeG α B r t' *ᵥ y) := by rw [gradeG_symm]
    _ = x ⬝ᵥ (gradeG α B r t *ᵥ (gradeG α B r t' *ᵥ y)) := (dot_mulVec_transpose _ _ _).symm
    _ = x ⬝ᵥ ((gradeG α B r t * gradeG α B r t') *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [gradeG_mul_ne B r t t' hne, Matrix.zero_mulVec, dotProduct_zero]

private lemma remOp_dot_zero_of_far {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (k t t' : ℕ) (h1 : t ≠ t') (h2 : t ≠ t' + 1) (h3 : t + 1 ≠ t')
    (x x' : lev α (k + 1) → ℝ)
    (hx : gradeG α B (k + 1) t *ᵥ x = x) (hx' : gradeG α B (k + 1) t' *ᵥ x' = x') :
    x ⬝ᵥ (remOp α B k *ᵥ x') = 0 := by
  unfold remOp
  rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have ha : x ⬝ᵥ ((upB α B k * (upB α B k)ᵀ) *ᵥ x') = 0 := by
    cases t' with
    | zero =>
      have hz : (upB α B k * (upB α B k)ᵀ) *ᵥ x' = 0 := by
        rw [← hx', Matrix.mulVec_mulVec, Matrix.mul_assoc, upBT_gradeG_zero, Matrix.mul_zero,
          Matrix.zero_mulVec]
      rw [hz, dotProduct_zero]
    | succ s =>
      refine gradeG_dot_zero_of_ne B (k + 1) t (s + 1) h1 x _ hx ?_
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← upB_gradeG B k s, Matrix.mul_assoc,
        ← upBT_gradeG_succ B k s, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx',
        Matrix.mulVec_mulVec]
  have hb : x ⬝ᵥ ((upB α B k * (upR α B k)ᵀ) *ᵥ x') = 0 := by
    refine gradeG_dot_zero_of_ne B (k + 1) t (t' + 1) h2 x _ hx ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← upB_gradeG B k t', Matrix.mul_assoc,
      ← upRT_gradeG B k t', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx',
      Matrix.mulVec_mulVec]
  have hc : x ⬝ᵥ ((upR α B k * (upB α B k)ᵀ) *ᵥ x') = 0 := by
    cases t' with
    | zero =>
      have hz : (upR α B k * (upB α B k)ᵀ) *ᵥ x' = 0 := by
        rw [← hx', Matrix.mulVec_mulVec, Matrix.mul_assoc, upBT_gradeG_zero, Matrix.mul_zero,
          Matrix.zero_mulVec]
      rw [hz, dotProduct_zero]
    | succ s =>
      refine gradeG_dot_zero_of_ne B (k + 1) t s (by omega) x _ hx ?_
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← upR_gradeG B k s, Matrix.mul_assoc,
        ← upBT_gradeG_succ B k s, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx',
        Matrix.mulVec_mulVec]
  rw [ha, hb, hc]; ring

private lemma remOp_dot_adj_eq {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (k t : ℕ) (x x' : lev α (k + 1) → ℝ)
    (hx : gradeG α B (k + 1) t *ᵥ x = x) (hx' : gradeG α B (k + 1) (t + 1) *ᵥ x' = x') :
    x ⬝ᵥ (remOp α B k *ᵥ x') = ((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upB α B k)ᵀ *ᵥ x') := by
  unfold remOp
  rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have ha : x ⬝ᵥ ((upB α B k * (upB α B k)ᵀ) *ᵥ x') = 0 := by
    refine gradeG_dot_zero_of_ne B (k + 1) t (t + 1) (by omega) x _ hx ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← upB_gradeG B k t, Matrix.mul_assoc,
      ← upBT_gradeG_succ B k t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx',
      Matrix.mulVec_mulVec]
  have hb : x ⬝ᵥ ((upB α B k * (upR α B k)ᵀ) *ᵥ x') = 0 := by
    refine gradeG_dot_zero_of_ne B (k + 1) t (t + 2) (by omega) x _ hx ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← upB_gradeG B k (t + 1), Matrix.mul_assoc,
      ← upRT_gradeG B k (t + 1), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx',
      Matrix.mulVec_mulVec]
  have hc : x ⬝ᵥ ((upR α B k * (upB α B k)ᵀ) *ᵥ x') =
      ((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upB α B k)ᵀ *ᵥ x') := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_transpose]
  rw [ha, hb, hc, zero_add, zero_add]

private lemma jwC_diff_bound (N k : ℕ) (c : ℕ → ℝ) (hN : 4 * (k + 1) ≤ N)
    {i j : ℕ} (hi : i ∈ Finset.range (k + 2)) (hj : j ∈ Finset.range (k + 2)) :
    |jwC N k c i - jwC N k c j| ≤
      (2 * ∑ l ∈ Finset.range (k + 1), |c l|) * Real.sqrt (N : ℝ) := by
  have hbd : ∀ idx ∈ Finset.range (k + 2),
      |jwC N k c idx| ≤ (∑ l ∈ Finset.range (k + 1), |c l|) * Real.sqrt (N : ℝ) := by
    intro idx _
    unfold jwC
    calc |∑ l ∈ Finset.Ico idx (k + 1), jdeltaC N k c l|
        ≤ ∑ l ∈ Finset.Ico idx (k + 1), |jdeltaC N k c l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (k + 1), |jdeltaC N k c l| :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
            (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ l ∈ Finset.range (k + 1), |c l| * Real.sqrt (N : ℝ) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' : l < k + 1 := Finset.mem_range.mp hl
          have hNR : 4 * ((k : ℝ) + 1) ≤ N := by exact_mod_cast hN
          have hlR : (l : ℝ) ≤ k := by exact_mod_cast (by omega : l ≤ k)
          have h1 : 1 ≤ (k : ℝ) + 1 - l := by linarith
          have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - k - 1 - l := by linarith
          have hNpos : (0 : ℝ) < N := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hjc : (N : ℝ) / 2 ≤ jc N k l := by
            unfold jc; nlinarith
          have hjd_nn : 0 ≤ jdelta N k l := by
            unfold jdelta; apply div_nonneg; · linarith
            · positivity
          have hjd_le : jdelta N k l ≤ Real.sqrt (N : ℝ) := by
            unfold jdelta
            have hden : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (jc N k l) := by
              have hsq1 : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
              have hsq2 : (2 * Real.sqrt (jc N k l)) ^ 2 = 4 * jc N k l := by
                rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
              nlinarith [Real.sqrt_nonneg (N : ℝ), Real.sqrt_nonneg (jc N k l), hjc]
            have hnum : (N : ℝ) - 2 * l ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
            have hden_pos : 0 < 2 * Real.sqrt (jc N k l) := by
              have : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
              linarith
            rw [div_le_iff₀ hden_pos]
            calc (N : ℝ) - 2 * l ≤ (N : ℝ) := hnum
              _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hNpos.le).symm
              _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (jc N k l)) :=
                  mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg _)
          unfold jdeltaC
          rw [abs_mul, abs_of_nonneg hjd_nn]
          exact mul_le_mul_of_nonneg_left hjd_le (abs_nonneg _)
      _ = (∑ l ∈ Finset.range (k + 1), |c l|) * Real.sqrt (N : ℝ) := (Finset.sum_mul _ _ _).symm
  calc |jwC N k c i - jwC N k c j|
      ≤ |jwC N k c i| + |jwC N k c j| := abs_sub _ _
    _ ≤ (∑ l ∈ Finset.range (k + 1), |c l|) * Real.sqrt (N : ℝ) +
          (∑ l ∈ Finset.range (k + 1), |c l|) * Real.sqrt (N : ℝ) :=
        add_le_add (hbd i hi) (hbd j hj)
    _ = (2 * ∑ l ∈ Finset.range (k + 1), |c l|) * Real.sqrt (N : ℝ) := by ring

/-! ### 4. Master finite-`N` general `(m, k)` block theorem (`YpotC_HY_general`) -/

/-- Lift a real symmetric quadratic-form domination to Marlon's complex `HY` predicate for ALL `d`. -/
theorem HY_of_real_quad {ι : Type} [Fintype ι] {d : ℕ} (Y : ι → ι → ℝ) (D : ι → ℝ)
    (hreal : ∀ v : ι → ℝ, ∑ S, ∑ S', (Y S S' - D S * Y S S' * D S') * (v S * v S') ≤ v ⬝ᵥ v) :
    HY (d := d) Y D := by
  intro u
  have hpoint : ∀ S S',
      (Y S S' - D S * Y S S' * D S') * (∑ j : Fin d, star (u S j) * u S' j).re =
        ∑ j : Fin d, ((Y S S' - D S * Y S S' * D S') * ((u S j).re * (u S' j).re) +
          (Y S S' - D S * Y S S' * D S') * ((u S j).im * (u S' j).im)) := by
    intro S S'
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  calc ∑ S, ∑ S', (Y S S' - D S * Y S S' * D S') * (∑ j, star (u S j) * u S' j).re
      = ∑ S, ∑ S', ∑ j : Fin d,
          ((Y S S' - D S * Y S S' * D S') * ((u S j).re * (u S' j).re) +
           (Y S S' - D S * Y S S' * D S') * ((u S j).im * (u S' j).im)) :=
        Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => hpoint S S'
    _ = ∑ j : Fin d,
          ((∑ S, ∑ S', (Y S S' - D S * Y S S' * D S') * ((u S j).re * (u S' j).re)) +
           (∑ S, ∑ S', (Y S S' - D S * Y S S' * D S') * ((u S j).im * (u S' j).im))) := by
        rw [Finset.sum_comm]
        have h1 : ∀ S, ∑ S', ∑ j : Fin d,
            ((Y S S' - D S * Y S S' * D S') * ((u S j).re * (u S' j).re) +
             (Y S S' - D S * Y S S' * D S') * ((u S j).im * (u S' j).im)) =
            ∑ j : Fin d, ∑ S',
            ((Y S S' - D S * Y S S' * D S') * ((u S j).re * (u S' j).re) +
             (Y S S' - D S * Y S S' * D S') * ((u S j).im * (u S' j).im)) :=
          fun S => Finset.sum_comm
        calc ∑ S', ∑ S, ∑ j : Fin d, _
            = ∑ S, ∑ S', ∑ j : Fin d, _ := Finset.sum_comm
          _ = ∑ S, ∑ j : Fin d, ∑ S', _ := Finset.sum_congr rfl fun S _ => h1 S
          _ = ∑ j : Fin d, ∑ S, ∑ S', _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ => by
              simp_rw [Finset.sum_add_distrib]
    _ ≤ ∑ j : Fin d, ((fun S => (u S j).re) ⬝ᵥ (fun S => (u S j).re) +
          (fun S => (u S j).im) ⬝ᵥ (fun S => (u S j).im)) :=
        Finset.sum_le_sum fun j _ => add_le_add (hreal fun S => (u S j).re) (hreal fun S => (u S j).im)
    _ = ∑ S, GroverLowerBound.nsq (u S) := by
        simp only [dotProduct, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold GroverLowerBound.nsq
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.normSq_apply]

/-- Main term coefficient comparison for adjacent grades `(t, t + 1)` in sector `b`. -/
private lemma adj_main_term_le {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (m k b t : ℕ) (c : ℕ → ℝ)
    (hsm : B.card ≤ m) (hbt1 : b + t + 1 ≤ k + 1) (ht1s : t + 1 ≤ B.card)
    (hN : 2 * (m + 2) * (k + 1) + 2 ≤ Fintype.card α)
    (hc : 0 ≤ c (b + t))
    (x x' : lev α (k + 1) → ℝ)
    (hxG : gradeG α B (k + 1) t *ᵥ x = x)
    (hxL : LapR α B (k + 1) *ᵥ x = betaR (Fintype.card α - B.card) b • x)
    (hx'G : gradeG α B (k + 1) (t + 1) *ᵥ x' = x') :
    let N := Fintype.card α
    let K := k + 1
    4 * |((jwC N k c (b + t) - jwC N k c (b + t + 1)) /
          (jlam N k (b + t) - dBT N B.card K b (t + 1))) * (x ⬝ᵥ (remOp α B k *ᵥ x'))| ≤
      (1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) *
        (2 * c (b + t) * JointFindAllCore.spinWeight m t *
          Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x' ⬝ᵥ x')) := by
  intro N K
  have hNlin := nat_bound_from_N hN
  have hNR : 2 * ((m : ℝ) + 2) * (K : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ ((m : ℝ) + 2) * (K : ℝ) := by positivity
    linarith
  have hbt_lt : b + t < k + 1 := by omega
  have hjw : jwC N k c (b + t) - jwC N k c (b + t + 1) = jdeltaC N k c (b + t) :=
    jwC_sub_succ N k c hbt_lt
  rw [hjw, remOp_dot_adj_eq B k t x x' hxG hx'G]
  -- Bound |x ⬝ᵥ remOp x'| = |(upRᵀ x) ⬝ᵥ (upBᵀ x')|
  have hdot : |((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upB α B k)ᵀ *ᵥ x')| ≤
      Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
        (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) *
      JointFindAllCore.spinWeight B.card t *
      Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x' ⬝ᵥ x') := by
    have hcs := abs_dot_le_sqrt ((upR α B k)ᵀ *ᵥ x) ((upB α B k)ᵀ *ᵥ x')
    have hR := upRT_mulVec_sq_eq B k t b (by omega) x hxG hxL
    have hB := upBT_mulVec_sq_le B k t x' hx'G
    have hRnn : 0 ≤ (((K - t : ℕ) : ℝ) - (b : ℝ)) *
        (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ)) := by
      have h1 : (b : ℝ) ≤ ((K - t : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ K - t)
      have h2 : ((K - t : ℕ) : ℝ) + (b : ℝ) ≤ ((N - B.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (K - t) + b ≤ N - B.card)
      exact mul_nonneg (by linarith) (by linarith)
    have hBnn : 0 ≤ ((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ) := by positivity
    have hsqR : Real.sqrt (((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upR α B k)ᵀ *ᵥ x)) =
        Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
          (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) * Real.sqrt (x ⬝ᵥ x) := by
      rw [hR, Real.sqrt_mul hRnn]
    have hsqB : Real.sqrt (((upB α B k)ᵀ *ᵥ x') ⬝ᵥ ((upB α B k)ᵀ *ᵥ x')) ≤
        JointFindAllCore.spinWeight B.card t * Real.sqrt (x' ⬝ᵥ x') := by
      unfold JointFindAllCore.spinWeight
      rw [← Real.sqrt_mul hBnn]
      exact Real.sqrt_le_sqrt hB
    calc |((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upB α B k)ᵀ *ᵥ x')|
        ≤ Real.sqrt (((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upR α B k)ᵀ *ᵥ x)) *
            Real.sqrt (((upB α B k)ᵀ *ᵥ x') ⬝ᵥ ((upB α B k)ᵀ *ᵥ x')) := hcs
      _ ≤ (Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
            (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) * Real.sqrt (x ⬝ᵥ x)) *
            (JointFindAllCore.spinWeight B.card t * Real.sqrt (x' ⬝ᵥ x')) := by
          rw [hsqR]
          exact mul_le_mul_of_nonneg_left hsqB (by positivity)
      _ = _ := by ring
  -- Bound the denominator jlam N k (b + t) - dBT N B.card K b (t + 1)
  have hden_eq : jlam N k (b + t) - dBT N B.card K b (t + 1) =
      ((N : ℝ) - 2 * ((b + t : ℕ) : ℝ)) +
        (jlam N k (b + (t + 1)) - dBT N B.card K b (t + 1)) := by
    have hsucc := jlam_sub_succ N k (b + t)
    have heq : b + (t + 1) = b + t + 1 := by omega
    rw [heq]; linarith
  have herr_d : |jlam N k (b + (t + 1)) - dBT N B.card K b (t + 1)| ≤ (K : ℝ) * (m : ℝ) := by
    rw [jlam_sub_dBT N B.card k b (t + 1) (by omega) (by omega), abs_mul]
    have h1 : 0 ≤ (k : ℝ) + 1 - b - (t + 1 : ℕ) := by
      have : (b : ℝ) + ((t + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hbt1
      linarith
    have h2 : (k : ℝ) + 1 - b - (t + 1 : ℕ) ≤ (K : ℝ) := by
      have : (0 : ℝ) ≤ (b : ℝ) + ((t + 1 : ℕ) : ℝ) := by positivity
      push_cast [K]; linarith
    have h3 : |(B.card : ℝ) - 2 * ((t + 1 : ℕ) : ℝ)| ≤ (m : ℝ) := by
      have htR : ((t + 1 : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast ht1s
      have hsR : (B.card : ℝ) ≤ m := by exact_mod_cast hsm
      rw [abs_le]; constructor <;> linarith
    rw [abs_of_nonneg h1]
    exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have hden_ge : (N : ℝ) / 2 ≤ jlam N k (b + t) - dBT N B.card K b (t + 1) := by
    have hdiff := (abs_le.mp herr_d).1
    have hbtR : ((b + t : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : b + t ≤ K)
    rw [hden_eq]; nlinarith
  have hden_pos : 0 < jlam N k (b + t) - dBT N B.card K b (t + 1) := by linarith
  have hnum_nn : 0 ≤ (N : ℝ) - 2 * ((b + t : ℕ) : ℝ) := by
    have hbtR : ((b + t : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : b + t ≤ K)
    nlinarith
  have hratio1 :
      ((N : ℝ) - 2 * ((b + t : ℕ) : ℝ)) / (jlam N k (b + t) - dBT N B.card K b (t + 1)) ≤
        1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ) := by
    have hdiff := (abs_le.mp herr_d).1
    have hnum_le : (N : ℝ) - 2 * ((b + t : ℕ) : ℝ) ≤
        (jlam N k (b + t) - dBT N B.card K b (t + 1)) + (K : ℝ) * (m : ℝ) := by
      rw [hden_eq]; linarith
    rw [div_le_iff₀ hden_pos]
    have hmul : (K : ℝ) * (m : ℝ) ≤ (2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) *
        (jlam N k (b + t) - dBT N B.card K b (t + 1)) := by
      calc (K : ℝ) * (m : ℝ)
          = (2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * ((N : ℝ) / 2) := by field_simp [hNpos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge (by positivity)
    linarith
  -- Bound the sqrt ratio √((u - b)(M + 1 - u - b)) / √(jc N k (b + t))
  have hub_eq : ((K - t : ℕ) : ℝ) - (b : ℝ) = (k : ℝ) + 1 - ((b + t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : t ≤ K)]; push_cast [K]; ring
  have hub_pos : 0 < (k : ℝ) + 1 - ((b + t : ℕ) : ℝ) := by
    have : ((b + t : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast hbt1
    linarith
  have hV_pos : 0 < (N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ) := by
    have : ((b + t : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : b + t ≤ K)
    have : (K : ℝ) = (k : ℝ) + 1 := by push_cast [K]; ring
    nlinarith
  have hV_ge : (N : ℝ) / 2 ≤ (N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ) := by
    have : ((b + t : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : b + t ≤ K)
    have : (K : ℝ) = (k : ℝ) + 1 := by push_cast [K]; ring
    nlinarith
  have hjc_pos : 0 < jc N k (b + t) := by
    unfold jc; exact mul_pos hub_pos hV_pos
  have hratio2 :
      Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
        (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) /
        Real.sqrt (jc N k (b + t)) ≤ 1 + (4 * (K : ℝ) + 2) / (N : ℝ) := by
    have hM_le : ((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ) ≤
        ((N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ)) + (2 * (K : ℝ) + 1) := by
      have hKt : ((K - t : ℕ) : ℝ) = (k : ℝ) + 1 - t := by
        rw [Nat.cast_sub (by omega : t ≤ K)]; push_cast [K]; ring
      rw [Nat.cast_sub (by omega : B.card ≤ N), hKt]
      have htR : (t : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : t ≤ K)
      have hK_eq : (K : ℝ) = (k : ℝ) + 1 := by push_cast [K]; ring
      have hs0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      push_cast; linarith
    have hM_nn : 0 ≤ ((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ) := by
      have : ((K - t : ℕ) : ℝ) + (b : ℝ) ≤ ((N - B.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (K - t) + b ≤ N - B.card)
      linarith
    have hquot :
        ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
          (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) / jc N k (b + t) ≤
        (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) ^ 2 := by
      unfold jc
      rw [hub_eq, mul_div_mul_left _ _ hub_pos.ne']
      have h1 : (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ)) /
          ((N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ)) ≤
          1 + (2 * (K : ℝ) + 1) / ((N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ)) := by
        rw [div_le_iff₀ hV_pos, add_mul, one_mul, div_mul_cancel₀ _ hV_pos.ne']
        exact hM_le
      have h2 : (2 * (K : ℝ) + 1) / ((N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ)) ≤
          (4 * (K : ℝ) + 2) / (N : ℝ) := by
        calc (2 * (K : ℝ) + 1) / ((N : ℝ) - (k : ℝ) - 1 - ((b + t : ℕ) : ℝ))
            ≤ (2 * (K : ℝ) + 1) / ((N : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) hV_ge
          _ = (4 * (K : ℝ) + 2) / (N : ℝ) := by field_simp [hNpos.ne']; ring
      have h3 : 1 + (4 * (K : ℝ) + 2) / (N : ℝ) ≤ (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) ^ 2 := by
        have hy : 0 ≤ (4 * (K : ℝ) + 2) / (N : ℝ) := by positivity
        nlinarith
      linarith
    rw [← Real.sqrt_div (mul_nonneg (by rw [hub_eq]; exact hub_pos.le) hM_nn)]
    calc Real.sqrt _ ≤ Real.sqrt ((1 + (4 * (K : ℝ) + 2) / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hquot
      _ = 1 + (4 * (K : ℝ) + 2) / (N : ℝ) := Real.sqrt_sq (by positivity)
  -- Put everything together!
  have hjd_nn : 0 ≤ jdeltaC N k c (b + t) := by
    unfold jdeltaC jdelta
    exact mul_nonneg hc (div_nonneg hnum_nn (by positivity))
  have hspin : JointFindAllCore.spinWeight B.card t ≤ JointFindAllCore.spinWeight m t :=
    JointFindAllCore.spinWeight_mono hsm t
  rw [abs_mul, abs_of_nonneg (div_nonneg hjd_nn hden_pos.le)]
  have hcoeff_eq :
      4 * (jdeltaC N k c (b + t) / (jlam N k (b + t) - dBT N B.card K b (t + 1))) *
        Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
          (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) =
      2 * c (b + t) *
        (((N : ℝ) - 2 * ((b + t : ℕ) : ℝ)) / (jlam N k (b + t) - dBT N B.card K b (t + 1))) *
        (Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
          (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) /
          Real.sqrt (jc N k (b + t))) := by
    unfold jdeltaC jdelta
    have hs_ne : Real.sqrt (jc N k (b + t)) ≠ 0 := (Real.sqrt_pos.mpr hjc_pos).ne'
    field_simp [hden_pos.ne', hs_ne]
    ring
  calc 4 * (jdeltaC N k c (b + t) / (jlam N k (b + t) - dBT N B.card K b (t + 1)) *
          |((upR α B k)ᵀ *ᵥ x) ⬝ᵥ ((upB α B k)ᵀ *ᵥ x')|)
      ≤ 4 * (jdeltaC N k c (b + t) / (jlam N k (b + t) - dBT N B.card K b (t + 1)) *
          (Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
            (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) *
            JointFindAllCore.spinWeight B.card t *
            Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x' ⬝ᵥ x'))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdot (div_nonneg hjd_nn hden_pos.le)) (by norm_num)
    _ = (4 * (jdeltaC N k c (b + t) / (jlam N k (b + t) - dBT N B.card K b (t + 1))) *
          Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
            (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ)))) *
          (JointFindAllCore.spinWeight B.card t * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x' ⬝ᵥ x')) := by ring
    _ = (2 * c (b + t) *
          (((N : ℝ) - 2 * ((b + t : ℕ) : ℝ)) / (jlam N k (b + t) - dBT N B.card K b (t + 1))) *
          (Real.sqrt ((((K - t : ℕ) : ℝ) - (b : ℝ)) *
            (((N - B.card : ℕ) : ℝ) + 1 - ((K - t : ℕ) : ℝ) - (b : ℝ))) /
            Real.sqrt (jc N k (b + t)))) *
          (JointFindAllCore.spinWeight B.card t * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x' ⬝ᵥ x')) := by
        rw [hcoeff_eq]
    _ ≤ (2 * c (b + t) * (1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) *
          (1 + (4 * (K : ℝ) + 2) / (N : ℝ))) *
          (JointFindAllCore.spinWeight m t * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x' ⬝ᵥ x')) := by
        refine mul_le_mul ?_ ?_
          (mul_nonneg (mul_nonneg (JointFindAllCore.spinWeight_nonneg _ _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))
          (by positivity)
        · have h1 := mul_le_mul hratio1 hratio2 (by positivity) (by positivity)
          calc 2 * c (b + t) * _ * _
              = (2 * c (b + t)) * (_ * _) := by ring
            _ ≤ (2 * c (b + t)) * ((1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) *
                  (1 + (4 * (K : ℝ) + 2) / (N : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hspin (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Fixed-`b` sector quadratic-form bound on `Pi b`. -/
private lemma sector_quad_le {α : Type} [Fintype α] [DecidableEq α]
    (B : Finset α) (m k b : ℕ) (c : ℕ → ℝ) (δ : ℝ)
    (hsm : B.card ≤ m) (hb : b < k + 2)
    (hN : 2 * (m + 2) * (k + 1) + 2 ≤ Fintype.card α)
    (hc : ∀ r < k + 1, 0 ≤ c r)
    (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2)
    (hblock : b < k + 1 → ∀ z : Fin (min m (k + 1 - b) + 1) → ℝ,
      |JointFindAllCore.tridiagQuad (min m (k + 1 - b))
        (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z| ≤
      (1 - δ) * JointFindAllCore.sqNorm z)
    (hN_slack :
      (1 + 2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) / (Fintype.card α : ℝ)) *
        (1 + (4 * ((k + 1 : ℕ) : ℝ) + 2) / (Fintype.card α : ℝ)) * (1 - δ) +
      (1152 * (((k + 1 : ℕ) : ℝ) + 1) * (∑ l ∈ Finset.range (k + 1), |c l|) *
        (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) / Real.sqrt (Fintype.card α : ℝ) ≤ 1)
    (w : lev α (k + 1) → ℝ)
    (hw : lagrangeProj (LapR α B (k + 1)) (Finset.range (k + 2))
            (betaR (Fintype.card α - B.card)) b *ᵥ w = w) :
    let P := aeval (johnson α (k + 1)) (jpolyC (Fintype.card α) k c)
    let SB := Matrix.diagonal (signB (r := k + 1) B)
    w ⬝ᵥ (P *ᵥ w) - (SB *ᵥ w) ⬝ᵥ (P *ᵥ (SB *ᵥ w)) ≤ w ⬝ᵥ w := by
  intro P SB
  let N := Fintype.card α
  let K := k + 1
  let M := N - B.card
  let Pi := lagrangeProj (LapR α B K) (Finset.range (K + 1)) (betaR M)
  let Q := lagrangeProj (johnson α K) (Finset.range (K + 1)) (jlam N k)
  let L_b := min B.card (K - b)
  have hNlin := nat_bound_from_N hN
  have hM2K : 2 * K ≤ M := by omega
  have hN2K : 2 * K ≤ N := by omega
  have hN4K : 4 * K ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb_mem : b ∈ Finset.range (K + 1) := Finset.mem_range.mpr hb
  have hbeta_inj : Set.InjOn (betaR M) (Finset.range (K + 1)) := betaR_injOn M K hM2K
  have hjlam_inj : Set.InjOn (jlam N k) (Finset.range (K + 1)) := jlam_injOn N k hN2K
  have hP_eq : P = ∑ j ∈ Finset.range (K + 1), jwC N k c j • Q j :=
    aeval_interpolate_eq_sum (johnson α K) (Finset.range (K + 1)) (jlam N k) (jwC N k c)
  have hPsymm : Pᵀ = P := aeval_transpose_symm (johnson α K) (johnson_symmG K) _
  -- Decompose w by grade t
  let x : ℕ → lev α K → ℝ := fun t => gradeG α B K t *ᵥ w
  have hxG : ∀ t, gradeG α B K t *ᵥ x t = x t := by
    intro t; simp only [x, Matrix.mulVec_mulVec, gradeG_mul_self]
  have hxL : ∀ t, LapR α B K *ᵥ x t = betaR M b • x t := by
    intro t
    have hcomm : LapR α B K * gradeG α B K t = gradeG α B K t * LapR α B K := LapR_comm_gradeG B K t
    have hLapw : LapR α B K *ᵥ w = betaR M b • w := by
      calc LapR α B K *ᵥ w = (LapR α B K * Pi b) *ᵥ w := by rw [← Matrix.mulVec_mulVec, hw]
        _ = (betaR M b • Pi b) *ᵥ w := by
            rw [lagrangeProj_mul_A (LapR α B K) (Finset.range (K + 1)) (betaR M) hbeta_inj
              (annih_LapR_full B K) hb_mem]
        _ = betaR M b • w := by rw [Matrix.smul_mulVec, hw]
    calc LapR α B K *ᵥ x t
        = (LapR α B K * gradeG α B K t) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      _ = (gradeG α B K t * LapR α B K) *ᵥ w := by rw [hcomm]
      _ = gradeG α B K t *ᵥ (LapR α B K *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = betaR M b • x t := by rw [hLapw, Matrix.mulVec_smul]
  have hx_zero_gt : ∀ t, L_b < t → x t = 0 := by
    intro t ht
    by_cases htB : B.card < t
    · simp only [x, gradeG_eq_zero_of_gt_card B K t htB, Matrix.zero_mulVec]
    · by_cases htK : K < t
      · have hzero : gradeG α B K t = 0 := by
          ext S S'; unfold gradeG; rw [Matrix.diagonal_apply, Matrix.zero_apply]
          by_cases hSS : S = S'
          · subst hSS
            have h1 : (S.1 ∩ B).card ≤ S.1.card := Finset.card_le_card Finset.inter_subset_left
            have hne : (S.1 ∩ B).card ≠ t := by rw [S.2] at h1; omega
            simp [hne]
          · simp [hSS]
        simp only [x, hzero, Matrix.zero_mulVec]
      · have hgt : K - b < t := by omega
        have hbnot : b ∉ Finset.range (K - t + 1) := by
          rw [Finset.mem_range]; omega
        have hvan : Pi b * gradeG α B K t = 0 :=
          lagrangeProj_vanish_of_sub_annih (LapR α B K) (gradeG α B K t)
            (Finset.range (K + 1)) (Finset.range (K - t + 1)) (betaR M)
            hbeta_inj (Finset.range_mono (by omega)) (annih_LapR B K t (by omega)) hb_mem hbnot
        have hcomm : Pi b * gradeG α B K t = gradeG α B K t * Pi b :=
          lagrangeProj_comm (LapR α B K) (gradeG α B K t) (LapR_comm_gradeG B K t) _ _ b
        calc x t = gradeG α B K t *ᵥ (Pi b *ᵥ w) := by rw [hw]
          _ = (gradeG α B K t * Pi b) *ᵥ w := Matrix.mulVec_mulVec _ _ _
          _ = 0 := by rw [← hcomm, hvan, Matrix.zero_mulVec]
  have hw_sum : w = ∑ t ∈ Finset.range (L_b + 1), x t := by
    have h1 : w = ∑ t ∈ Finset.range (K + 1), x t := by
      calc w = (1 : Matrix (lev α K) (lev α K) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (∑ t ∈ Finset.range (K + 1), gradeG α B K t) *ᵥ w := by rw [gradeG_sum B K]
        _ = ∑ t ∈ Finset.range (K + 1), x t := Matrix.sum_mulVec _ _ _
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht => ?_
    rw [Finset.mem_range] at ht
    exact hx_zero_gt t (by omega)
  have hSw_sum : SB *ᵥ w = ∑ t ∈ Finset.range (L_b + 1), ((-1 : ℝ) ^ t) • x t := by
    have hSx : ∀ t, SB *ᵥ x t = ((-1 : ℝ) ^ t) • x t := by
      intro t
      have hmat : SB * gradeG α B K t = ((-1 : ℝ) ^ t) • gradeG α B K t := by
        ext S S'
        dsimp only [SB]
        simp only [gradeG, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply,
          smul_eq_mul, signB]
        by_cases hSS : S = S'
        · subst hSS; by_cases hS : (S.1 ∩ B).card = t <;> simp [hS]
        · simp [hSS]
      rw [← hxG t, Matrix.mulVec_mulVec, hmat, Matrix.smul_mulVec]
    calc SB *ᵥ w = SB *ᵥ (∑ t ∈ Finset.range (L_b + 1), x t) := by rw [← hw_sum]
      _ = ∑ t ∈ Finset.range (L_b + 1), SB *ᵥ x t := Matrix.mulVec_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun t _ => hSx t
  have hw_norm : w ⬝ᵥ w = ∑ t ∈ Finset.range (L_b + 1), x t ⬝ᵥ x t := by
    conv_lhs => rw [hw_sum]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [dotProduct_sum, Finset.sum_eq_single t]
    · intro t' _ hne; exact gradeG_dot_zero_of_ne B K t t' (Ne.symm hne) (x t) (x t') (hxG t) (hxG t')
    · intro h; exact absurd ht h
  -- Expand the difference quadratic form as a double sum over t, t'
  have hquad_exp :
      w ⬝ᵥ (P *ᵥ w) - (SB *ᵥ w) ⬝ᵥ (P *ᵥ (SB *ᵥ w)) =
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) := by
    have hA : w ⬝ᵥ (P *ᵥ w) =
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1), x t ⬝ᵥ (P *ᵥ x t') := by
      conv_lhs => rw [hw_sum]
      rw [Matrix.mulVec_sum, sum_dotProduct]
      exact Finset.sum_congr rfl fun t _ => dotProduct_sum _ _ _
    have hB : (SB *ᵥ w) ⬝ᵥ (P *ᵥ (SB *ᵥ w)) =
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          ((-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) := by
      rw [hSw_sum, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t' _ => ?_
    ring
  -- If b = K (so L_b = 0), the sum has only (0, 0) which is 0!
  by_cases hbK : b = K
  · have hLb0 : L_b = 0 := by simp [L_b, hbK]
    rw [hquad_exp, hLb0]
    simp [dot_self_nonneg]
  -- Now b < K! Split the double sum into adjacent pairs (t, t+1) / (t+1, t) and far pairs
  have hb_lt : b < K := by omega
  have hpartition :
      ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
        (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) =
      (∑ t ∈ Finset.range L_b, 4 * (x t ⬝ᵥ (P *ᵥ x (t + 1)))) +
      ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
        if t ≠ t' ∧ t' ≠ t + 1 ∧ t ≠ t' + 1 then
          (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t'))
        else 0 := by
    have hpoint : ∀ t t',
        (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) =
        (if t' = t + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) +
        (if t = t' + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) +
        (if t ≠ t' ∧ t' ≠ t + 1 ∧ t ≠ t' + 1 then
          (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) else 0) := by
      intro t t'
      by_cases h0 : t = t'
      · subst h0
        have hsq : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by
          rw [← mul_pow]; norm_num
        simp [hsq]
      · by_cases h1 : t' = t + 1
        · subst h1
          have hpow : (-1 : ℝ) ^ t * (-1 : ℝ) ^ (t + 1) = -1 := by
            rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
          have hne2 : t ≠ t + 1 + 1 := by omega
          have hne3 : ¬ (t ≠ t + 1 ∧ t + 1 ≠ t + 1 ∧ t ≠ t + 1 + 1) := by omega
          simp only [hne2, hne3, ↓reduceIte, hpow]; ring
        · by_cases h2 : t = t' + 1
          · subst h2
            have hpow : (-1 : ℝ) ^ (t' + 1) * (-1 : ℝ) ^ t' = -1 := by
              rw [pow_succ, mul_comm ((-1 : ℝ) ^ t'), mul_assoc, ← mul_pow]; norm_num
            have hne1 : t' ≠ t' + 1 + 1 := by omega
            have hne3 : ¬ (t' + 1 ≠ t' ∧ t' ≠ t' + 1 + 1 ∧ t' + 1 ≠ t' + 1) := by omega
            simp only [hne1, hne3, ↓reduceIte, hpow]; ring
          · simp only [h1, h2, ↓reduceIte, zero_add]
            exact (ite_eq_left_iff.mpr fun h => absurd ⟨h0, h1, h2⟩ h).symm
    have hexp_sum :
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) =
        ((∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
            if t' = t + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) +
         (∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
            if t = t' + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0)) +
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          if t ≠ t' ∧ t' ≠ t + 1 ∧ t ≠ t' + 1 then
            (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) else 0 := by
      calc ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
            (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t'))
          = ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
              ((if t' = t + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) +
               (if t = t' + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) +
               (if t ≠ t' ∧ t' ≠ t + 1 ∧ t ≠ t' + 1 then
                 (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t')) else 0)) :=
            Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => hpoint t t'
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hexp_sum]
    congr 1
    have hP1 :
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          (if t' = t + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) =
        ∑ t ∈ Finset.range L_b, 2 * (x t ⬝ᵥ (P *ᵥ x (t + 1))) := by
      rw [Finset.sum_range_succ]
      have hlast : ∑ t' ∈ Finset.range (L_b + 1),
          (if t' = L_b + 1 then 2 * (x L_b ⬝ᵥ (P *ᵥ x t')) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' => ?_
        have : t' < L_b + 1 := Finset.mem_range.mp ht'
        have hne : t' ≠ L_b + 1 := by omega
        simp only [hne, ↓reduceIte]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t + 1 ∈ Finset.range (L_b + 1) := by
        rw [Finset.mem_range] at ht ⊢; omega
      simp only [Finset.sum_ite_eq' _ (t + 1), ht', ↓reduceIte]
    have hP2 :
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          (if t = t' + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x t')) else 0) =
        ∑ t' ∈ Finset.range L_b, 2 * (x t' ⬝ᵥ (P *ᵥ x (t' + 1))) := by
      rw [Finset.sum_comm, Finset.sum_range_succ]
      have hlast : ∑ t ∈ Finset.range (L_b + 1),
          (if t = L_b + 1 then 2 * (x t ⬝ᵥ (P *ᵥ x L_b)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have : t < L_b + 1 := Finset.mem_range.mp ht
        have hne : t ≠ L_b + 1 := by omega
        simp only [hne, ↓reduceIte]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun t' ht' => ?_
      have h1 : t' + 1 ∈ Finset.range (L_b + 1) := by
        rw [Finset.mem_range] at ht' ⊢; omega
      simp only [Finset.sum_ite_eq' _ (t' + 1), h1, ↓reduceIte]
      have hsym : x (t' + 1) ⬝ᵥ (P *ᵥ x t') = x t' ⬝ᵥ (P *ᵥ x (t' + 1)) := by
        rw [dot_mulVec_transpose, hPsymm, dotProduct_comm]
      rw [hsym]
    rw [hP1, hP2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  -- Set up uniform perturbation constants
  set C_sum : ℝ := ∑ l ∈ Finset.range (k + 1), |c l|
  set W : ℝ := 2 * C_sum * Real.sqrt (N : ℝ)
  set C_r : ℝ := 3 * (((k : ℝ) + 1) * ((m : ℝ) + 1))
  have hCsum0 : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW0 : 0 ≤ W := by positivity
  have hCr0 : 0 ≤ C_r := by positivity
  have hWbd : ∀ i ∈ Finset.range (K + 1), ∀ j ∈ Finset.range (K + 1), |jwC N k c i - jwC N k c j| ≤ W :=
    fun i hi j hj => jwC_diff_bound N k c hN4K hi hj
  -- Perturbation remainder bound for any pair t ≠ t' in range (L_b + 1)
  have hrem_pair : ∀ t ∈ Finset.range (L_b + 1), ∀ t' ∈ Finset.range (L_b + 1), t ≠ t' →
      |x t ⬝ᵥ (P *ᵥ x t') -
        ((jwC N k c (b + t) - jwC N k c (b + t')) /
          (jlam N k (b + t) - dBT N B.card K b t')) * (x t ⬝ᵥ (remOp α B k *ᵥ x t'))| ≤
      (144 * C_sum * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 / Real.sqrt (N : ℝ)) *
        (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t')) := by
    intro t ht t' ht' hne
    have htL : t ≤ L_b := by have := Finset.mem_range.mp ht; omega
    have ht'L : t' ≤ L_b := by have := Finset.mem_range.mp ht'; omega
    have hproj := proj_ip_approx (johnson α K) (johnson_symmG K) (Finset.range (K + 1))
      (jlam N k) (jwC N k c) hjlam_inj (johnson_annihG α k)
      (x t) (x t') (remOp α B k *ᵥ x t) (remOp α B k *ᵥ x t')
      (dBT N B.card K b t) (dBT N B.card K b t') ((N : ℝ) / 2) W
      (b + t) (b + t')
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) (by omega)
      (gradeG_dot_zero_of_ne B K t t' hne (x t) (x t') (hxG t) (hxG t'))
      (johnson_mulVec_decomp B k t b (by omega) (x t) (hxG t) (hxL t))
      (johnson_mulVec_decomp B k t' b (by omega) (x t') (hxG t') (hxL t'))
      (by linarith)
      (fun j hj hjn => gap_dBT_lower N m B.card k b t j hsm (by omega) (by omega)
        (Finset.mem_range.mp hj) hjn hN)
      (fun j hj hjn => gap_dBT_lower N m B.card k b t' j hsm (by omega) (by omega)
        (Finset.mem_range.mp hj) hjn hN)
      hW0 hWbd
    dsimp only at hproj
    rw [← hP_eq] at hproj
    have hr1 : Real.sqrt ((remOp α B k *ᵥ x t) ⬝ᵥ (remOp α B k *ᵥ x t)) ≤
        C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t ⬝ᵥ x t) := by
      have h := remOp_mulVec_sq_le B m k t b hsm (by omega) (by omega) (x t) (hxG t) (hxL t)
      have hsq : Real.sqrt ((9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) * (N : ℝ) * (x t ⬝ᵥ x t)) =
          C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t ⬝ᵥ x t) := by
        have hCeq : 9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 = C_r ^ 2 := by simp [C_r]; ring
        rw [hCeq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hCr0]
      rw [← hsq]; exact Real.sqrt_le_sqrt h
    have hr2 : Real.sqrt ((remOp α B k *ᵥ x t') ⬝ᵥ (remOp α B k *ᵥ x t')) ≤
        C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t' ⬝ᵥ x t') := by
      have h := remOp_mulVec_sq_le B m k t' b hsm (by omega) (by omega) (x t') (hxG t') (hxL t')
      have hsq : Real.sqrt ((9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) * (N : ℝ) * (x t' ⬝ᵥ x t')) =
          C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t' ⬝ᵥ x t') := by
        have hCeq : 9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 = C_r ^ 2 := by simp [C_r]; ring
        rw [hCeq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hCr0]
      rw [← hsq]; exact Real.sqrt_le_sqrt h
    refine hproj.trans ?_
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hdivN : ((N : ℝ) * Real.sqrt (N : ℝ)) / ((N : ℝ) / 2) ^ 2 = 4 / Real.sqrt (N : ℝ) := by
      rw [div_eq_div_iff (by positivity) hsqN_ne]
      calc (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
          = (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = (N : ℝ) * (N : ℝ) := by rw [hsqN]
        _ = 4 * ((N : ℝ) / 2) ^ 2 := by ring
    calc 2 * W * Real.sqrt ((remOp α B k *ᵥ x t) ⬝ᵥ (remOp α B k *ᵥ x t)) *
            Real.sqrt ((remOp α B k *ᵥ x t') ⬝ᵥ (remOp α B k *ᵥ x t')) / ((N : ℝ) / 2) ^ 2
        ≤ 2 * W * (C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t ⬝ᵥ x t)) *
            (C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t' ⬝ᵥ x t')) / ((N : ℝ) / 2) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [mul_assoc (2 * W), mul_assoc (2 * W)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
      _ = (36 * C_sum * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) *
            (((N : ℝ) * Real.sqrt (N : ℝ)) / ((N : ℝ) / 2) ^ 2) *
            (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t')) := by
          have hCeq : C_r * C_r = 9 * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 := by simp [C_r]; ring
          have hW_eq : W = 2 * C_sum * Real.sqrt (N : ℝ) := rfl
          rw [hW_eq]
          calc 2 * (2 * C_sum * Real.sqrt (N : ℝ)) * (C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t ⬝ᵥ x t)) *
                (C_r * Real.sqrt (N : ℝ) * Real.sqrt (x t' ⬝ᵥ x t')) / ((N : ℝ) / 2) ^ 2
              = (4 * C_sum * (C_r * C_r)) *
                  (((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) / ((N : ℝ) / 2) ^ 2) *
                  (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t')) := by ring
            _ = _ := by rw [hCeq, hsqN]; ring
      _ = (144 * C_sum * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 / Real.sqrt (N : ℝ)) *
            (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t')) := by
          rw [hdivN]; ring
  -- Bound the main adjacent sum via hblock
  set E_c : ℝ := 144 * C_sum * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 / Real.sqrt (N : ℝ)
  have hEc0 : 0 ≤ E_c := by positivity
  have hadj_bound :
      ∑ t ∈ Finset.range L_b, 4 * (x t ⬝ᵥ (P *ᵥ x (t + 1))) ≤
        (1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) * (1 - δ) * (w ⬝ᵥ w) +
        4 * E_c * ∑ t ∈ Finset.range L_b, Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) := by
    have hstep : ∀ t ∈ Finset.range L_b,
        4 * (x t ⬝ᵥ (P *ᵥ x (t + 1))) ≤
          (1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) *
            (2 * c (b + t) * JointFindAllCore.spinWeight m t *
              Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))) +
          4 * E_c * (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))) := by
      intro t ht
      have htL : t < L_b := Finset.mem_range.mp ht
      have hp := hrem_pair t (Finset.mem_range.mpr (by omega)) (t + 1) (Finset.mem_range.mpr (by omega)) (by omega)
      have hm_le := adj_main_term_le B m k b t c hsm (by omega) (by omega) hN (hc (b + t) (by omega))
        (x t) (x (t + 1)) (hxG t) (hxL t) (hxG (t + 1))
      dsimp only at hm_le
      have habs : x t ⬝ᵥ (P *ᵥ x (t + 1)) ≤
          |((jwC N k c (b + t) - jwC N k c (b + (t + 1))) /
            (jlam N k (b + t) - dBT N B.card K b (t + 1))) * (x t ⬝ᵥ (remOp α B k *ᵥ x (t + 1)))| +
          E_c * (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))) := by
        have h1 := (abs_le.mp hp).2
        have h2 := le_abs_self (((jwC N k c (b + t) - jwC N k c (b + (t + 1))) /
            (jlam N k (b + t) - dBT N B.card K b (t + 1))) * (x t ⬝ᵥ (remOp α B k *ᵥ x (t + 1))))
        linarith
      have heq1 : b + (t + 1) = b + t + 1 := by omega
      rw [heq1] at habs
      linarith
    have hsum_adj := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib] at hsum_adj
    have hsum_f1 :
        ∑ t ∈ Finset.range L_b,
          (1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) *
            (2 * c (b + t) * JointFindAllCore.spinWeight m t *
              Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))) =
        (1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) *
          ∑ t ∈ Finset.range L_b,
            2 * c (b + t) * JointFindAllCore.spinWeight m t *
              Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) :=
      (Finset.mul_sum _ _ _).symm
    have hsum_f2 :
        ∑ t ∈ Finset.range L_b,
          4 * E_c * (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))) =
        4 * E_c * ∑ t ∈ Finset.range L_b,
          Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) :=
      (Finset.mul_sum _ _ _).symm
    rw [hsum_f1, hsum_f2] at hsum_adj
    -- Bound the tridiagonal sum by hblock via zero-padded norm vector z : Fin (min m (K - b) + 1) → ℝ
    let L_max := min m (K - b)
    have hLL : L_b ≤ L_max := min_le_min hsm le_rfl
    let z : Fin (L_max + 1) → ℝ := fun i => if i.val ≤ L_b then Real.sqrt (x i.val ⬝ᵥ x i.val) else 0
    have hz_sq : JointFindAllCore.sqNorm z = w ⬝ᵥ w := by
      unfold JointFindAllCore.sqNorm
      rw [Finset.sum_fin_eq_sum_range, hw_norm]
      symm
      calc ∑ i ∈ Finset.range (L_b + 1), x i ⬝ᵥ x i
          = ∑ i ∈ Finset.range (L_b + 1),
              (if h : i < L_max + 1 then (z ⟨i, h⟩) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi1 : i ≤ L_b := by have := Finset.mem_range.mp hi; omega
            have hi2 : i < L_max + 1 := by omega
            simp only [hi2, ↓reduceDIte, z, hi1, ↓reduceIte, Real.sq_sqrt (dot_self_nonneg _)]
        _ = ∑ i ∈ Finset.range (L_max + 1),
              (if h : i < L_max + 1 then (z ⟨i, h⟩) ^ 2 else 0) := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 => ?_
            have hlt : i < L_max + 1 := Finset.mem_range.mp hi1
            have hgt : ¬ i ≤ L_b := by rw [Finset.mem_range] at hi2; omega
            simp [hlt, z, hgt]
    have htri_eq :
        ∑ t ∈ Finset.range L_b,
          2 * c (b + t) * JointFindAllCore.spinWeight m t *
            Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) =
        JointFindAllCore.tridiagQuad L_max
          (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z := by
      unfold JointFindAllCore.tridiagQuad
      rw [Finset.sum_fin_eq_sum_range]
      calc ∑ t ∈ Finset.range L_b,
            2 * c (b + t) * JointFindAllCore.spinWeight m t *
              Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))
          = ∑ t ∈ Finset.range L_b,
              if h : t < L_max then
                2 * (c (b + t) * JointFindAllCore.spinWeight m t) *
                  z ⟨t, by omega⟩ * z ⟨t + 1, by omega⟩
              else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht1 : t < L_b := Finset.mem_range.mp ht
            have ht2 : t < L_max := by omega
            have ht_le : t ≤ L_b := by omega
            have ht1_le : t + 1 ≤ L_b := by omega
            simp only [ht2, ↓reduceDIte, z, ht_le, ht1_le, ↓reduceIte]
            ring
        _ = ∑ t ∈ Finset.range L_max,
              if h : t < L_max then
                2 * (c (b + t) * JointFindAllCore.spinWeight m t) *
                  z ⟨t, by omega⟩ * z ⟨t + 1, by omega⟩
              else 0 := by
            refine Finset.sum_subset (Finset.range_mono hLL) fun t ht1 ht2 => ?_
            have ht_lt : t < L_max := Finset.mem_range.mp ht1
            have ht_ge : ¬ t + 1 ≤ L_b := by rw [Finset.mem_range] at ht2; omega
            simp only [ht_lt, ↓reduceDIte, z, ht_ge, ↓reduceIte, mul_zero]
    have htri_le :
        ∑ t ∈ Finset.range L_b,
          2 * c (b + t) * JointFindAllCore.spinWeight m t *
            Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) ≤
        (1 - δ) * (w ⬝ᵥ w) := by
      rw [htri_eq, ← hz_sq]
      exact (le_abs_self _).trans (hblock hb_lt z)
    have hmul := mul_le_mul_of_nonneg_left htri_le
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ))
        (by positivity : (0 : ℝ) ≤ 1 + (4 * (K : ℝ) + 2) / (N : ℝ)))
    linarith [hsum_adj, hmul]
  -- Bound the far pairs sum
  have hfar_bound :
      ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
        (if t ≠ t' ∧ t' ≠ t + 1 ∧ t ≠ t' + 1 then
          (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t'))
        else 0) ≤
      2 * E_c * ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
        Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t' ht' => ?_
    split_ifs with hcond
    · have h0 := remOp_dot_zero_of_far B k t t' hcond.1 hcond.2.2 (Ne.symm hcond.2.1)
        (x t) (x t') (hxG t) (hxG t')
      have hp := hrem_pair t ht t' ht' hcond.1
      rw [h0, mul_zero, sub_zero] at hp
      have hsign : |1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t'| ≤ 2 := by
        have h1 : |(-1 : ℝ) ^ t * (-1 : ℝ) ^ t'| = 1 := by
          rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul]
        calc |1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t'|
            ≤ |1| + |(-1 : ℝ) ^ t * (-1 : ℝ) ^ t'| := abs_sub _ _
          _ = 2 := by rw [h1, abs_one]; norm_num
      calc (1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t'))
          ≤ |(1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t') * (x t ⬝ᵥ (P *ᵥ x t'))| := le_abs_self _
        _ = |1 - (-1 : ℝ) ^ t * (-1 : ℝ) ^ t'| * |x t ⬝ᵥ (P *ᵥ x t')| := abs_mul _ _
        _ ≤ 2 * (E_c * (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t'))) :=
            mul_le_mul hsign hp (abs_nonneg _) (by norm_num)
        _ = 2 * E_c * (Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t')) := by ring
    · positivity
  -- Bound the total pairwise norm sums by (L_b + 1) * (w ⬝ᵥ w) ≤ (K + 1) * (w ⬝ᵥ w)
  have hsum_adj_norm :
      ∑ t ∈ Finset.range L_b, Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1)) ≤
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t') := by
    calc ∑ t ∈ Finset.range L_b, Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))
        ≤ ∑ t ∈ Finset.range L_b, ∑ t' ∈ Finset.range (L_b + 1),
            Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t') := by
          refine Finset.sum_le_sum fun t ht => ?_
          exact Finset.single_le_sum
            (f := fun t' => Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t'))
            (fun _ _ => by positivity)
            (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hsum_all_norm :
      ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
        Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t') ≤
      ((K : ℝ) + 1) * (w ⬝ᵥ w) := by
    have h1 :
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t') ≤
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          (x t ⬝ᵥ x t + x t' ⬝ᵥ x t') / 2 := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
      have hsq := sq_nonneg (Real.sqrt (x t ⬝ᵥ x t) - Real.sqrt (x t' ⬝ᵥ x t'))
      have hs1 := Real.sq_sqrt (dot_self_nonneg (x t))
      have hs2 := Real.sq_sqrt (dot_self_nonneg (x t'))
      nlinarith
    have h2 :
        ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          (x t ⬝ᵥ x t + x t' ⬝ᵥ x t') / 2 =
        ((L_b + 1 : ℕ) : ℝ) * (w ⬝ᵥ w) := by
      calc ∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
            (x t ⬝ᵥ x t + x t' ⬝ᵥ x t') / 2
          = (∑ t ∈ Finset.range (L_b + 1), ∑ _t' ∈ Finset.range (L_b + 1), (x t ⬝ᵥ x t) / 2) +
            (∑ _t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1), (x t' ⬝ᵥ x t') / 2) := by
              simp_rw [add_div, Finset.sum_add_distrib]
        _ = ((L_b + 1 : ℕ) : ℝ) * ((w ⬝ᵥ w) / 2) + ((L_b + 1 : ℕ) : ℝ) * ((w ⬝ᵥ w) / 2) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
                ← Finset.sum_div, ← hw_norm]
        _ = ((L_b + 1 : ℕ) : ℝ) * (w ⬝ᵥ w) := by ring
    have h3 : ((L_b + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast (by omega : L_b + 1 ≤ K + 1)
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (dot_self_nonneg w)))
  -- Final assembly!
  have h8 : 8 * E_c * ((K : ℝ) + 1) =
      (1152 * ((K : ℝ) + 1) * C_sum * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) / Real.sqrt (N : ℝ) := by
    simp only [E_c]; ring
  have hcomb :
      w ⬝ᵥ (P *ᵥ w) - (SB *ᵥ w) ⬝ᵥ (P *ᵥ (SB *ᵥ w)) ≤
      ((1 + 2 * (K : ℝ) * (m : ℝ) / (N : ℝ)) * (1 + (4 * (K : ℝ) + 2) / (N : ℝ)) * (1 - δ) +
        (1152 * ((K : ℝ) + 1) * C_sum * (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2) / Real.sqrt (N : ℝ)) *
        (w ⬝ᵥ w) := by
    rw [hquad_exp, hpartition]
    have htot := add_le_add hadj_bound hfar_bound
    have herr_sum :
        4 * E_c * (∑ t ∈ Finset.range L_b, Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x (t + 1) ⬝ᵥ x (t + 1))) +
        2 * E_c * (∑ t ∈ Finset.range (L_b + 1), ∑ t' ∈ Finset.range (L_b + 1),
          Real.sqrt (x t ⬝ᵥ x t) * Real.sqrt (x t' ⬝ᵥ x t')) ≤
        8 * E_c * ((K : ℝ) + 1) * (w ⬝ᵥ w) := by
      have ha := mul_le_mul_of_nonneg_left (hsum_adj_norm.trans hsum_all_norm) (by positivity : (0 : ℝ) ≤ 4 * E_c)
      have hb := mul_le_mul_of_nonneg_left hsum_all_norm (by positivity : (0 : ℝ) ≤ 2 * E_c)
      have h0 : 0 ≤ E_c * ((K : ℝ) + 1) * (w ⬝ᵥ w) :=
        mul_nonneg (mul_nonneg hEc0 (by positivity)) (dot_self_nonneg w)
      linarith
    rw [h8] at herr_sum
    linarith
  exact hcomb.trans (by
    calc _ ≤ 1 * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_right hN_slack (dot_self_nonneg w)
      _ = w ⬝ᵥ w := one_mul _)

/-- Explicit constructive finite-`N` threshold `YpotC_N0 m k c δ` for `YpotC_HY_general_explicit`.
Depends ONLY on `(m, k, c, δ)` — completely independent of the finite type `α`, the subset `B`
(`B.card ≤ m`), and the Hilbert-space dimension `d`. Note that `k` here indexes `(k + 1)`-subsets
(matching `GroverParallel.Ypot` in `FindAllJohnsonPotential.lean`); `relCost_floor_general_johnson`
uses Google's `k ≥ 1` and passes `k - 1`. -/
noncomputable def YpotC_N0 (m k : ℕ) (c : ℕ → ℝ) (δ : ℝ) : ℕ :=
  let K : ℕ := k + 1
  let δ' : ℝ := min δ (1 / 2)
  let A1 : ℝ := 2 * (K : ℝ) * (m : ℝ)
  let A2 : ℝ := 4 * (K : ℝ) + 2
  let A3 : ℝ := 1152 * ((K : ℝ) + 1) * (∑ l ∈ Finset.range (k + 1), |c l|) *
    (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2
  let Btot : ℝ := A1 + A2 + A1 * A2 + A3
  let S₀ : ℕ := Nat.floor (Btot / δ') + 1
  max (2 * (m + 2) * K + 2) (S₀ * S₀ + 1)

/-- **EXPLICIT CONSTRUCTIVE FINITE-`N` GENERAL `(m, k)` BLOCK THEOREM (`YpotC_HY_general_explicit`):**
For EVERY `m : ℕ`, EVERY `k : ℕ` (representing `(k + 1)`-subsets), EVERY weight sequence
`c : ℕ → ℝ` nonnegative on `r < k + 1`, and EVERY slack `δ > 0` such that all limiting shifted
tridiagonal blocks `b < k + 1` satisfy
  `|tridiagQuad (min m (k + 1 - b)) (fun t => c (b + t) * spinWeight m t) z| ≤ (1 - δ) * sqNorm z`,
for EVERY finite type `α` with `YpotC_N0 m k c δ ≤ Fintype.card α`, EVERY subset `B : Finset α`
with `B.card ≤ m`, and EVERY Hilbert-space dimension `d : ℕ`:
  `HY (d := d) (YpotC α k c) (signB B)`. -/
theorem YpotC_HY_general_explicit (m k : ℕ) (c : ℕ → ℝ) (δ : ℝ)
    (hc : ∀ r < k + 1, 0 ≤ c r) (hδ : 0 < δ)
    (hblock : ∀ b < k + 1, ∀ z : Fin (min m (k + 1 - b) + 1) → ℝ,
      |JointFindAllCore.tridiagQuad (min m (k + 1 - b))
        (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z| ≤
      (1 - δ) * JointFindAllCore.sqNorm z) :
    ∀ (α : Type) [Fintype α] [DecidableEq α],
      YpotC_N0 m k c δ ≤ Fintype.card α → ∀ B : Finset α, B.card ≤ m → ∀ d : ℕ,
      HY (d := d) (YpotC α k c) (signB B) := by
  -- Clamp δ' := min δ (1 / 2) so 0 < δ' ≤ 1/2
  set δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hblock' : ∀ b < k + 1, ∀ z : Fin (min m (k + 1 - b) + 1) → ℝ,
      |JointFindAllCore.tridiagQuad (min m (k + 1 - b))
        (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z| ≤
      (1 - δ') * JointFindAllCore.sqNorm z := by
    intro b hb z
    have hsq0 : 0 ≤ JointFindAllCore.sqNorm z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : 1 - δ ≤ 1 - δ' := by linarith [min_le_left δ (1 / 2)]
    exact (hblock b hb z).trans (mul_le_mul_of_nonneg_right hle hsq0)
  -- Unpack the explicit threshold YpotC_N0 m k c δ
  set K : ℕ := k + 1
  set A1 : ℝ := 2 * (K : ℝ) * (m : ℝ)
  set A2 : ℝ := 4 * (K : ℝ) + 2
  set A3 : ℝ := 1152 * ((K : ℝ) + 1) * (∑ l ∈ Finset.range (k + 1), |c l|) *
    (((k : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2
  set Btot : ℝ := A1 + A2 + A1 * A2 + A3
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by
    have hcs : 0 ≤ ∑ l ∈ Finset.range (k + 1), |c l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hBtot : 0 ≤ Btot := by positivity
  set S₀ : ℕ := Nat.floor (Btot / δ') + 1
  have hS₀ : Btot / δ' < (S₀ : ℝ) := by
    simpa only [S₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Btot / δ')
  intro α _ _ hN_all B hsm d
  have hN_eq : YpotC_N0 m k c δ = max (2 * (m + 2) * K + 2) (S₀ * S₀ + 1) := rfl
  rw [hN_eq] at hN_all
  have hN : 2 * (m + 2) * K + 2 ≤ Fintype.card α := le_trans (le_max_left _ _) hN_all
  have hNS : S₀ * S₀ + 1 ≤ Fintype.card α := le_trans (le_max_right _ _) hN_all
  have hNpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hsqN_gt : Btot / δ' < Real.sqrt (Fintype.card α : ℝ) := by
    have h1 : (S₀ : ℝ) < Real.sqrt (Fintype.card α : ℝ) := by
      rw [Real.lt_sqrt (Nat.cast_nonneg S₀)]
      have : (S₀ : ℝ) ^ 2 < (Fintype.card α : ℝ) := by
        have : S₀ * S₀ < Fintype.card α := by omega
        have hcast : ((S₀ * S₀ : ℕ) : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      exact this
    linarith
  have hN_slack :
      (1 + A1 / (Fintype.card α : ℝ)) * (1 + A2 / (Fintype.card α : ℝ)) * (1 - δ') +
        A3 / Real.sqrt (Fintype.card α : ℝ) ≤ 1 := by
    have hsq_pos : 0 < Real.sqrt (Fintype.card α : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsq_le_N : Real.sqrt (Fintype.card α : ℝ) ≤ (Fintype.card α : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card α)
      have h2 := Real.mul_self_sqrt hNpos.le
      nlinarith [Real.sqrt_nonneg (Fintype.card α : ℝ)]
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card α : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card α)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Fintype.card α : ℝ) := Real.sqrt_le_sqrt h1
    have hinv1 : 1 / (Fintype.card α : ℝ) ≤ 1 / Real.sqrt (Fintype.card α : ℝ) :=
      one_div_le_one_div_of_le hsq_pos hsq_le_N
    have hinv2 : 1 / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) ≤ 1 / Real.sqrt (Fintype.card α : ℝ) := by
      refine one_div_le_one_div_of_le hsq_pos ?_
      nlinarith
    have hexp :
        (1 + A1 / (Fintype.card α : ℝ)) * (1 + A2 / (Fintype.card α : ℝ)) ≤
        1 + (A1 + A2 + A1 * A2) / Real.sqrt (Fintype.card α : ℝ) := by
      have hEq :
          (1 + A1 / (Fintype.card α : ℝ)) * (1 + A2 / (Fintype.card α : ℝ)) =
          1 + A1 * (1 / (Fintype.card α : ℝ)) + A2 * (1 / (Fintype.card α : ℝ)) +
            (A1 * A2) * (1 / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ))) := by
        field_simp [hNpos.ne']; ring
      rw [hEq]
      have ha1 := mul_le_mul_of_nonneg_left hinv1 hA1
      have ha2 := mul_le_mul_of_nonneg_left hinv1 hA2
      have ha12 := mul_le_mul_of_nonneg_left hinv2 (mul_nonneg hA1 hA2)
      have hsum : (A1 + A2 + A1 * A2) / Real.sqrt (Fintype.card α : ℝ) =
          A1 * (1 / Real.sqrt (Fintype.card α : ℝ)) + A2 * (1 / Real.sqrt (Fintype.card α : ℝ)) +
            (A1 * A2) * (1 / Real.sqrt (Fintype.card α : ℝ)) := by ring
      linarith
    have h1md : 0 ≤ 1 - δ' := by linarith
    have h1md1 : 1 - δ' ≤ 1 := by linarith
    have hBdiv : Btot / Real.sqrt (Fintype.card α : ℝ) ≤ δ' := by
      rw [div_le_iff₀ hsq_pos]
      rw [div_lt_iff₀ hδ'0] at hsqN_gt
      linarith
    calc (1 + A1 / (Fintype.card α : ℝ)) * (1 + A2 / (Fintype.card α : ℝ)) * (1 - δ') +
            A3 / Real.sqrt (Fintype.card α : ℝ)
        ≤ (1 + (A1 + A2 + A1 * A2) / Real.sqrt (Fintype.card α : ℝ)) * (1 - δ') +
            A3 / Real.sqrt (Fintype.card α : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hexp h1md]
      _ ≤ (1 - δ') + (A1 + A2 + A1 * A2) / Real.sqrt (Fintype.card α : ℝ) * 1 +
            A3 / Real.sqrt (Fintype.card α : ℝ) := by
          have : 0 ≤ (A1 + A2 + A1 * A2) / Real.sqrt (Fintype.card α : ℝ) := by positivity
          nlinarith
      _ = 1 - δ' + Btot / Real.sqrt (Fintype.card α : ℝ) := by simp only [Btot]; ring
      _ ≤ 1 := by linarith
  -- Lift from real quadratic form via HY_of_real_quad and decompose across LapR sectors Pi b!
  refine HY_of_real_quad (YpotC α k c) (signB B) fun v => ?_
  set P := aeval (johnson α K) (jpolyC (Fintype.card α) k c)
  set SB := Matrix.diagonal (signB (r := K) B)
  set M := Fintype.card α - B.card
  set Pi := lagrangeProj (LapR α B K) (Finset.range (K + 1)) (betaR M)
  have hNlin := nat_bound_from_N hN
  have hbeta_inj : Set.InjOn (betaR M) (Finset.range (K + 1)) := betaR_injOn M K (by omega)
  have hPi_symm : ∀ b, (Pi b)ᵀ = Pi b := fun b => lagrangeProj_symm _ (LapR_symm B K) _ _ b
  have hPi_id : ∀ b ∈ Finset.range (K + 1), Pi b * Pi b = Pi b :=
    fun b hb => lagrangeProj_mul_self _ _ _ hbeta_inj (annih_LapR_full B K) hb
  have hPi_ne : ∀ b ∈ Finset.range (K + 1), ∀ b' ∈ Finset.range (K + 1), b ≠ b' → Pi b * Pi b' = 0 :=
    fun b hb b' hb' hne => lagrangeProj_mul_ne _ _ _ hbeta_inj (annih_LapR_full B K) hb hb' hne
  have hPi_sum : ∑ b ∈ Finset.range (K + 1), Pi b = 1 :=
    lagrangeProj_sum _ _ _ hbeta_inj (annih_LapR_full B K)
  have hPi_comm_P : ∀ b, Pi b * P = P * Pi b := by
    intro b
    have h1 : LapR α B K * P = P * LapR α B K := by
      have hcommJ : LapR α B K * johnson α K = johnson α K * LapR α B K := LapR_comm_johnson B k
      -- P is a polynomial in johnson α K; prove LapR commutes with aeval (johnson α K) p
      have hcomm_p : ∀ p : ℝ[X], LapR α B K * aeval (johnson α K) p = aeval (johnson α K) p * LapR α B K := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
        | monomial n a =>
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', ← Matrix.mul_assoc, hcommJ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
      exact hcomm_p _
    exact lagrangeProj_comm (LapR α B K) P h1 _ _ b
  have hPi_comm_SB : ∀ b, Pi b * SB = SB * Pi b := by
    intro b
    have hS_eq : SB = ∑ t ∈ Finset.range (K + 1), ((-1 : ℝ) ^ t) • gradeG α B K t := by
      ext S S'
      rw [Matrix.sum_apply]
      simp only [SB, signB, gradeG, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hSS : S = S'
      · subst hSS
        simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
        have hlt : (S.1 ∩ B).card < K + 1 := by
          have h1 : (S.1 ∩ B).card ≤ S.1.card := Finset.card_le_card Finset.inter_subset_left
          rw [S.2] at h1; omega
        rw [Finset.sum_eq_single (S.1 ∩ B).card]
        · simp
        · intro t _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hlt) h
      · simp [hSS]
    have hLap_S : LapR α B K * SB = SB * LapR α B K := by
      rw [hS_eq, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, LapR_comm_gradeG B K t]
    exact lagrangeProj_comm (LapR α B K) SB hLap_S _ _ b
  -- Relate the YpotC sum to v ⬝ᵥ (P *ᵥ v) - (SB *ᵥ v) ⬝ᵥ (P *ᵥ (SB *ᵥ v))
  have hY_eq :
      ∑ S, ∑ S', (YpotC α k c S S' - signB B S * YpotC α k c S S' * signB B S') * (v S * v S') =
      v ⬝ᵥ (P *ᵥ v) - (SB *ᵥ v) ⬝ᵥ (P *ᵥ (SB *ᵥ v)) := by
    have hdiag_cancel : ∀ S S',
        YpotC α k c S S' - signB B S * YpotC α k c S S' * signB B S' =
        P S S' - signB B S * P S S' * signB B S' := by
      intro S S'
      by_cases hSS : S = S'
      · subst hSS
        have hsq : signB B S * signB B S = 1 := by
          unfold signB; rw [← mul_pow]; norm_num
        rw [YpotC_diag]
        have h0 : P S S - signB B S * P S S * signB B S = P S S * (1 - signB B S * signB B S) := by ring
        rw [h0, hsq]; ring
      · unfold YpotC
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hSS, sub_zero]
        rfl
    have h1 : v ⬝ᵥ (P *ᵥ v) = ∑ S, ∑ S', P S S' * (v S * v S') := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => by ring
    have h2 : (SB *ᵥ v) ⬝ᵥ (P *ᵥ (SB *ᵥ v)) =
        ∑ S, ∑ S', (signB B S * P S S' * signB B S') * (v S * v S') := by
      have hSBv : SB *ᵥ v = fun S => signB B S * v S := by
        funext S; simp [SB, Matrix.mulVec_diagonal]
      rw [hSBv]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [hdiag_cancel S S']; ring
  -- Orthogonal decomposition across sectors b ∈ range (K + 1)
  have hPi_orth_dot : ∀ b ∈ Finset.range (K + 1), ∀ b' ∈ Finset.range (K + 1), b ≠ b' →
      ∀ u w : lev α K → ℝ, (Pi b *ᵥ u) ⬝ᵥ (Pi b' *ᵥ w) = 0 := by
    intro b hb b' hb' hne u w
    calc (Pi b *ᵥ u) ⬝ᵥ (Pi b' *ᵥ w)
        = ((Pi b)ᵀ *ᵥ u) ⬝ᵥ (Pi b' *ᵥ w) := by rw [hPi_symm b]
      _ = u ⬝ᵥ (Pi b *ᵥ (Pi b' *ᵥ w)) := (dot_mulVec_transpose (Pi b) u _).symm
      _ = u ⬝ᵥ ((Pi b * Pi b') *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hPi_ne b hb b' hb' hne, Matrix.zero_mulVec, dotProduct_zero]
  have hdecomp_P : v ⬝ᵥ (P *ᵥ v) = ∑ b ∈ Finset.range (K + 1), (Pi b *ᵥ v) ⬝ᵥ (P *ᵥ (Pi b *ᵥ v)) := by
    have hv : v = ∑ b ∈ Finset.range (K + 1), Pi b *ᵥ v := by
      rw [← Matrix.sum_mulVec, hPi_sum, Matrix.one_mulVec]
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [dotProduct_sum, Finset.sum_eq_single b]
    · intro b' hb' hne
      calc (Pi b *ᵥ v) ⬝ᵥ (P *ᵥ (Pi b' *ᵥ v))
          = (Pi b *ᵥ v) ⬝ᵥ (Pi b' *ᵥ (P *ᵥ v)) := by
            rw [Matrix.mulVec_mulVec, ← hPi_comm_P b', ← Matrix.mulVec_mulVec]
        _ = 0 := hPi_orth_dot b hb b' hb' (Ne.symm hne) v (P *ᵥ v)
    · intro h; exact absurd hb h
  have hdecomp_S :
      (SB *ᵥ v) ⬝ᵥ (P *ᵥ (SB *ᵥ v)) =
      ∑ b ∈ Finset.range (K + 1), (SB *ᵥ (Pi b *ᵥ v)) ⬝ᵥ (P *ᵥ (SB *ᵥ (Pi b *ᵥ v))) := by
    have hSv : SB *ᵥ v = ∑ b ∈ Finset.range (K + 1), Pi b *ᵥ (SB *ᵥ v) := by
      rw [← Matrix.sum_mulVec, hPi_sum, Matrix.one_mulVec]
    have hswap : ∀ b, Pi b *ᵥ (SB *ᵥ v) = SB *ᵥ (Pi b *ᵥ v) := by
      intro b; rw [Matrix.mulVec_mulVec, hPi_comm_SB b, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [hSv]
    rw [Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [dotProduct_sum, Finset.sum_eq_single b]
    · rw [hswap b]
    · intro b' hb' hne
      calc (Pi b *ᵥ (SB *ᵥ v)) ⬝ᵥ (P *ᵥ (Pi b' *ᵥ (SB *ᵥ v)))
          = (Pi b *ᵥ (SB *ᵥ v)) ⬝ᵥ (Pi b' *ᵥ (P *ᵥ (SB *ᵥ v))) := by
            congr 1; rw [Matrix.mulVec_mulVec, ← hPi_comm_P b', ← Matrix.mulVec_mulVec]
        _ = 0 := hPi_orth_dot b hb b' hb' (Ne.symm hne) (SB *ᵥ v) (P *ᵥ (SB *ᵥ v))
    · intro h; exact absurd hb h
  have hdecomp_norm : v ⬝ᵥ v = ∑ b ∈ Finset.range (K + 1), (Pi b *ᵥ v) ⬝ᵥ (Pi b *ᵥ v) := by
    have hv : v = ∑ b ∈ Finset.range (K + 1), Pi b *ᵥ v := by
      rw [← Matrix.sum_mulVec, hPi_sum, Matrix.one_mulVec]
    conv_lhs => rw [hv]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [dotProduct_sum, Finset.sum_eq_single b]
    · intro b' hb' hne
      exact hPi_orth_dot b hb b' hb' (Ne.symm hne) v v
    · intro h; exact absurd hb h
  rw [hY_eq, hdecomp_P, hdecomp_S, ← Finset.sum_sub_distrib, hdecomp_norm]
  refine Finset.sum_le_sum fun b hb => ?_
  exact sector_quad_le B m k b c δ' hsm (Finset.mem_range.mp hb) hN hc hδ'0 hδ'1
    (fun hblt z => hblock' b hblt z) hN_slack (Pi b *ᵥ v)
    (by rw [Matrix.mulVec_mulVec, hPi_id b hb])

/-- Existential wrapper around `YpotC_HY_general_explicit` using the explicit threshold `YpotC_N0`. -/
theorem YpotC_HY_general (m k : ℕ) (c : ℕ → ℝ) (δ : ℝ)
    (hc : ∀ r < k + 1, 0 ≤ c r) (hδ : 0 < δ)
    (hblock : ∀ b < k + 1, ∀ z : Fin (min m (k + 1 - b) + 1) → ℝ,
      |JointFindAllCore.tridiagQuad (min m (k + 1 - b))
        (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z| ≤
      (1 - δ) * JointFindAllCore.sqNorm z) :
    ∃ N₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
      N₀ ≤ Fintype.card α → ∀ B : Finset α, B.card ≤ m → ∀ d : ℕ,
      HY (d := d) (YpotC α k c) (signB B) :=
  ⟨YpotC_N0 m k c δ, YpotC_HY_general_explicit m k c δ hc hδ hblock⟩

end GroverParallel
