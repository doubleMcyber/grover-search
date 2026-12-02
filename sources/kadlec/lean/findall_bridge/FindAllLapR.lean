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
import LowerBounds.Grover.FindAllJohnson
import LowerBounds.Grover.FindAllBlockPoly
import Mathlib

/-!
# Split-Set Johnson Operators (`upB`, `upR`), Level-Independent `R`-Laplacian (`LapR`),
  Annihilating Polynomial, Lagrange Projectors, and Elementary Schur Row-Sum Bounds

Directly on Marlon Moenius's `lev α r` space (no `TensorProduct`, no sigma-type splitting,
no spectral theorem, and no `B`-side eigenvalue decomposition!), for any `B : Finset α`:

1. `up α r = upB α B r + upR α B r`, yielding `johnson_split_BR`.
2. `LapR α B r` has level-independent eigenvalues `betaR (|α| - |B|) b = b * (M + 1 - b)`,
   commutes with `upR`, `upB`, `johnson`, and the `B`-grade projector `gradeG α B r t`, and
   satisfies `annih_LapR`:
     `aeval (LapR α B r) (∏ b ∈ range (r - t + 1), (X - C (betaR M b))) * gradeG α B r t = 0`.
3. Generic `lagrangeProj` suite turning any real symmetric matrix with distinct annihilating roots
   into pairwise orthogonal symmetric idempotents summing to `1`.
4. Elementary row-sum Cauchy–Schwarz bounds for `upB`, `upBᵀ`, and `upB * upBᵀ - t • 1`, plus
   the exact identity `‖upRᵀ x‖₂² = (u - b)(M + 1 - u - b) ‖x‖₂²` on `gradeG t ∩ Pi b`.
-/

open scoped Matrix Polynomial
open Polynomial

namespace GroverParallel

section SplitOps

variable {α : Type*} [DecidableEq α]

/-- Up operator adding one element of `B`. -/
def upB (α : Type*) [DecidableEq α] (B : Finset α) (r : ℕ) :
    Matrix (lev α (r + 1)) (lev α r) ℝ :=
  fun S T => if T.1 ⊆ S.1 ∧ (S.1 \ T.1) ⊆ B then 1 else 0

/-- Up operator adding one element outside `B` (in `R = α \ B`). -/
def upR (α : Type*) [DecidableEq α] (B : Finset α) (r : ℕ) :
    Matrix (lev α (r + 1)) (lev α r) ℝ :=
  fun S T => if T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) B then 1 else 0

/-- Diagonal projector onto `r`-subsets `S` having `|S ∩ B| = t`. -/
def gradeG (α : Type*) [DecidableEq α] (B : Finset α) (r t : ℕ) :
    Matrix (lev α r) (lev α r) ℝ :=
  Matrix.diagonal fun S => if (S.1 ∩ B).card = t then 1 else 0

/-- Number of elements of `S` outside `B`. -/
def uCard {α : Type*} [DecidableEq α] (B : Finset α) {r : ℕ} (S : lev α r) : ℕ :=
  (S.1 \ B).card

/-- Level-independent eigenvalues `β_b = b * (M + 1 - b)` of `LapR`. -/
noncomputable def betaR (M b : ℕ) : ℝ :=
  (b : ℝ) * ((M : ℝ) + 1 - (b : ℝ))

lemma uCard_add_inter_card (B : Finset α) {r : ℕ} (S : lev α r) :
    uCard B S + (S.1 ∩ B).card = r := by
  unfold uCard
  rw [Finset.card_sdiff_add_card_inter, S.2]

lemma sdiff_eq_singleton_of_subset {r : ℕ} {S : lev α (r + 1)} {T : lev α r}
    (hTS : T.1 ⊆ S.1) : ∃ x, S.1 \ T.1 = {x} ∧ x ∉ T.1 ∧ S.1 = insert x T.1 := by
  have hcard : (S.1 \ T.1).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hTS
    have hS := S.2; have hT := T.2; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hxmem : x ∈ S.1 \ T.1 := by rw [hx]; exact Finset.mem_singleton_self x
  rw [Finset.mem_sdiff] at hxmem
  refine ⟨x, hx, hxmem.2, ?_⟩
  have hun : (S.1 \ T.1) ∪ T.1 = S.1 := Finset.sdiff_union_of_subset hTS
  rw [hx, Finset.singleton_union] at hun
  exact hun.symm

lemma upB_apply (B : Finset α) {r : ℕ} (S : lev α (r + 1)) (T : lev α r) :
    upB α B r S T = if T.1 ⊆ S.1 ∧ (S.1 \ T.1) ⊆ B then 1 else 0 := rfl

lemma upR_apply (B : Finset α) {r : ℕ} (S : lev α (r + 1)) (T : lev α r) :
    upR α B r S T = if T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) B then 1 else 0 := rfl

theorem up_eq_upB_add_upR (B : Finset α) (r : ℕ) :
    up α r = upB α B r + upR α B r := by
  ext S T
  rw [Matrix.add_apply, up_apply, upB_apply, upR_apply]
  by_cases hTS : T.1 ⊆ S.1
  · obtain ⟨x, hx, _, _⟩ := sdiff_eq_singleton_of_subset hTS
    simp only [hTS, ↓reduceIte, hx]
    by_cases hxB : x ∈ B <;> simp [hxB]
  · simp [hTS]

theorem johnson_split_BR [Fintype α] (B : Finset α) (r : ℕ) :
    johnson α (r + 1) =
      upB α B r * (upB α B r)ᵀ + upR α B r * (upR α B r)ᵀ +
      upB α B r * (upR α B r)ᵀ + upR α B r * (upB α B r)ᵀ - ((r : ℝ) + 1) • 1 := by
  rw [johnson_eq α r, up_eq_upB_add_upR B r, Matrix.transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add]
  abel

/-! ### Grade shift identities for `upB`, `upR`, and `gradeG` -/

lemma gradeG_symm (B : Finset α) (r t : ℕ) : (gradeG α B r t)ᵀ = gradeG α B r t := by
  unfold gradeG; exact Matrix.diagonal_transpose _

lemma gradeG_mul_self [Fintype α] (B : Finset α) (r t : ℕ) :
    gradeG α B r t * gradeG α B r t = gradeG α B r t := by
  unfold gradeG
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext S; split_ifs <;> simp

lemma gradeG_mul_ne [Fintype α] (B : Finset α) (r t t' : ℕ) (hne : t ≠ t') :
    gradeG α B r t * gradeG α B r t' = 0 := by
  unfold gradeG
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; funext S
  by_cases h : (S.1 ∩ B).card = t
  · simp [h, hne]
  · simp [h]

lemma gradeG_sum (B : Finset α) (r : ℕ) :
    ∑ t ∈ Finset.range (r + 1), gradeG α B r t = 1 := by
  ext S S'
  rw [Matrix.sum_apply, Matrix.one_apply]
  unfold gradeG
  simp only [Matrix.diagonal_apply]
  by_cases hSS : S = S'
  · subst hSS
    have hle : (S.1 ∩ B).card < r + 1 := by
      have h1 : (S.1 ∩ B).card ≤ S.1.card := Finset.card_le_card Finset.inter_subset_left
      rw [S.2] at h1; omega
    simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_range, hle]
  · simp [hSS]

lemma gradeG_eq_zero_of_gt_card (B : Finset α) (r t : ℕ) (ht : B.card < t) :
    gradeG α B r t = 0 := by
  ext S S'
  unfold gradeG
  simp only [Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · have : (S.1 ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · rfl
  · rfl

lemma upR_preserves_inter {r : ℕ} (B : Finset α) {S : lev α (r + 1)} {T : lev α r}
    (hTS : T.1 ⊆ S.1) (hdisj : Disjoint (S.1 \ T.1) B) :
    S.1 ∩ B = T.1 ∩ B ∧ uCard B S = uCard B T + 1 := by
  obtain ⟨x, hx, _, hS⟩ := sdiff_eq_singleton_of_subset hTS
  rw [hx, Finset.disjoint_singleton_left] at hdisj
  have hinter : S.1 ∩ B = T.1 ∩ B := by
    rw [hS, Finset.insert_inter_of_notMem hdisj]
  have hu : uCard B S = uCard B T + 1 := by
    have h1 := uCard_add_inter_card B S
    have h2 := uCard_add_inter_card B T
    rw [hinter] at h1; omega
  exact ⟨hinter, hu⟩

lemma upB_shifts_inter {r : ℕ} (B : Finset α) {S : lev α (r + 1)} {T : lev α r}
    (hTS : T.1 ⊆ S.1) (hsub : S.1 \ T.1 ⊆ B) :
    (S.1 ∩ B).card = (T.1 ∩ B).card + 1 ∧ uCard B S = uCard B T ∧ S.1 \ B = T.1 \ B := by
  obtain ⟨x, hx, hxT, hS⟩ := sdiff_eq_singleton_of_subset hTS
  rw [hx, Finset.singleton_subset_iff] at hsub
  have hinter : S.1 ∩ B = insert x (T.1 ∩ B) := by
    rw [hS, Finset.insert_inter_of_mem hsub]
  have hxTB : x ∉ T.1 ∩ B := fun h => hxT (Finset.mem_inter.mp h).1
  have hcard : (S.1 ∩ B).card = (T.1 ∩ B).card + 1 := by
    rw [hinter, Finset.card_insert_of_notMem hxTB]
  have hsdiff : S.1 \ B = T.1 \ B := by
    rw [hS, Finset.insert_sdiff_of_mem _ hsub]
  exact ⟨hcard, congrArg Finset.card hsdiff, hsdiff⟩

theorem upR_gradeG [Fintype α] (B : Finset α) (r t : ℕ) :
    upR α B r * gradeG α B r t = gradeG α B (r + 1) t * upR α B r := by
  ext S T
  unfold gradeG
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, upR_apply]
  by_cases h : T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) B
  · have hi := (upR_preserves_inter B h.1 h.2).1
    simp only [h, hi]; ring
  · simp only [h, ↓reduceIte, zero_mul, mul_zero]

theorem upRT_gradeG [Fintype α] (B : Finset α) (r t : ℕ) :
    (upR α B r)ᵀ * gradeG α B (r + 1) t = gradeG α B r t * (upR α B r)ᵀ := by
  have h := congrArg Matrix.transpose (upR_gradeG B r t)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, gradeG_symm, gradeG_symm] at h
  exact h.symm

theorem upB_gradeG [Fintype α] (B : Finset α) (r t : ℕ) :
    upB α B r * gradeG α B r t = gradeG α B (r + 1) (t + 1) * upB α B r := by
  ext S T
  unfold gradeG
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, upB_apply]
  by_cases h : T.1 ⊆ S.1 ∧ S.1 \ T.1 ⊆ B
  · have hi := (upB_shifts_inter B h.1 h.2).1
    simp only [h, hi]
    by_cases ht : (T.1 ∩ B).card = t <;> simp [ht]
  · simp only [h, ↓reduceIte, zero_mul, mul_zero]

theorem upBT_gradeG_succ [Fintype α] (B : Finset α) (r t : ℕ) :
    (upB α B r)ᵀ * gradeG α B (r + 1) (t + 1) = gradeG α B r t * (upB α B r)ᵀ := by
  have h := congrArg Matrix.transpose (upB_gradeG B r t)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, gradeG_symm, gradeG_symm] at h
  exact h.symm

theorem upBT_gradeG_zero [Fintype α] (B : Finset α) (r : ℕ) :
    (upB α B r)ᵀ * gradeG α B (r + 1) 0 = 0 := by
  ext T S
  unfold gradeG
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, upB_apply, Matrix.zero_apply]
  by_cases h : T.1 ⊆ S.1 ∧ S.1 \ T.1 ⊆ B
  · have hi := (upB_shifts_inter B h.1 h.2).1
    have hne : (S.1 ∩ B).card ≠ 0 := by omega
    simp only [h, hne, ↓reduceIte, mul_zero]
  · simp only [h, ↓reduceIte, zero_mul]

/-! ### Exact entry formulas and commutators for `upR` and `upB` -/

section Commutators

variable [Fintype α]

omit [DecidableEq α] in
private lemma sum_lev_boole (r : ℕ) (P : Finset α → Prop) [DecidablePred P] :
    (∑ T : lev α r, if P T.1 then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (Finset α)).filter (fun T => T.card = r ∧ P T)).card : ℝ) := by
  have h := Finset.sum_subtype (p := fun T : Finset α => T.card = r) (F := inferInstance)
    ((Finset.univ : Finset (Finset α)).filter (fun T => T.card = r)) (by simp)
    (fun T => if P T then (1 : ℝ) else 0)
  rw [← h, Finset.sum_boole, Finset.filter_filter]

private lemma card_insert_outside (B : Finset α) {r : ℕ} (T : lev α r) :
    ((Finset.univ : Finset (Finset α)).filter
      (fun S => S.card = r + 1 ∧ T.1 ⊆ S ∧ Disjoint (S \ T.1) B)).card =
    (Fintype.card α - B.card) - uCard B T := by
  have hTB : (T.1 ∪ B).card = uCard B T + B.card := by
    unfold uCard
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right : B ⊆ T.1 ∪ B)
    rw [Finset.union_sdiff_right] at h
    exact h.symm
  have h1 : (Finset.univ \ (T.1 ∪ B)).card = (Fintype.card α - B.card) - uCard B T := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTB]
    omega
  rw [← h1]
  symm
  refine Finset.card_bij (fun x _ => insert x T.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Finset.subset_insert x T.1, ?_⟩
    · rw [Finset.card_insert_of_notMem hx.1, T.2]
    · rw [Finset.insert_sdiff_cancel hx.1, Finset.disjoint_singleton_left]
      exact hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hx₁ hx₂
    have hmem : x₁ ∈ insert x₂ T.1 := by rw [← heq]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert] at hmem
    exact hmem.resolve_right hx₁.1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hcard, hsub, hdisj⟩ := hS
    obtain ⟨x, hx, hxT, hS_eq⟩ := sdiff_eq_singleton_of_subset (S := ⟨S, hcard⟩) (T := T) hsub
    rw [hx, Finset.disjoint_singleton_left] at hdisj
    refine ⟨x, ?_, hS_eq.symm⟩
    simp [hxT, hdisj]

private lemma card_erase_outside (B : Finset α) {r : ℕ} (S : lev α (r + 1)) :
    ((Finset.univ : Finset (Finset α)).filter
      (fun T => T.card = r ∧ T ⊆ S.1 ∧ Disjoint (S.1 \ T) B)).card =
    uCard B S := by
  unfold uCard
  symm
  refine Finset.card_bij (fun x _ => S.1.erase x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Finset.erase_subset x S.1, ?_⟩
    · rw [Finset.card_erase_of_mem hx.1, S.2]; omega
    · have hsd : S.1 \ S.1.erase x = {x} := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hna⟩; by_contra hne; exact hna ⟨hne, ha⟩
        · rintro rfl; exact ⟨hx.1, fun h => h.1 rfl⟩
      rw [hsd, Finset.disjoint_singleton_left]
      exact hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sdiff] at hx₁ hx₂
    by_contra hne
    have hmem : x₁ ∈ S.1.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁.1⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨hcard, hsub, hdisj⟩ := hT
    obtain ⟨x, hx, hxT, hS_eq⟩ := sdiff_eq_singleton_of_subset (S := S) (T := ⟨T, hcard⟩) hsub
    rw [hx, Finset.disjoint_singleton_left] at hdisj
    refine ⟨x, Finset.mem_sdiff.mpr ⟨by rw [hS_eq]; exact Finset.mem_insert_self _ _, hdisj⟩, ?_⟩
    rw [hS_eq, Finset.erase_insert hxT]

private lemma card_insert_inside (B : Finset α) {r : ℕ} (T : lev α r) :
    ((Finset.univ : Finset (Finset α)).filter
      (fun S => S.card = r + 1 ∧ T.1 ⊆ S ∧ S \ T.1 ⊆ B)).card =
    B.card - (T.1 ∩ B).card := by
  have h1 : (B \ T.1).card = B.card - (T.1 ∩ B).card := by
    have h := Finset.card_sdiff_add_card_inter B T.1
    rw [Finset.inter_comm] at h; omega
  rw [← h1]
  symm
  refine Finset.card_bij (fun x _ => insert x T.1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Finset.subset_insert x T.1, ?_⟩
    · rw [Finset.card_insert_of_notMem hx.2, T.2]
    · rw [Finset.insert_sdiff_cancel hx.2, Finset.singleton_subset_iff]; exact hx.1
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_sdiff] at hx₁ hx₂
    have hmem : x₁ ∈ insert x₂ T.1 := by rw [← heq]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_insert] at hmem
    exact hmem.resolve_right hx₁.2
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hcard, hsub, hB⟩ := hS
    obtain ⟨x, hx, hxT, hS_eq⟩ := sdiff_eq_singleton_of_subset (S := ⟨S, hcard⟩) (T := T) hsub
    rw [hx, Finset.singleton_subset_iff] at hB
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hB, hxT⟩, hS_eq.symm⟩

private lemma card_erase_inside (B : Finset α) {r : ℕ} (S : lev α (r + 1)) :
    ((Finset.univ : Finset (Finset α)).filter
      (fun T => T.card = r ∧ T ⊆ S.1 ∧ S.1 \ T ⊆ B)).card =
    (S.1 ∩ B).card := by
  symm
  refine Finset.card_bij (fun x _ => S.1.erase x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_inter] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Finset.erase_subset x S.1, ?_⟩
    · rw [Finset.card_erase_of_mem hx.1, S.2]; omega
    · intro a ha
      rw [Finset.mem_sdiff, Finset.mem_erase] at ha
      have hax : a = x := by by_contra hne; exact ha.2 ⟨hne, ha.1⟩
      rw [hax]; exact hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_inter] at hx₁ hx₂
    by_contra hne
    have hmem : x₁ ∈ S.1.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁.1⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨hcard, hsub, hB⟩ := hT
    obtain ⟨x, hx, hxT, hS_eq⟩ := sdiff_eq_singleton_of_subset (S := S) (T := ⟨T, hcard⟩) hsub
    rw [hx, Finset.singleton_subset_iff] at hB
    refine ⟨x, Finset.mem_inter.mpr ⟨by rw [hS_eq]; exact Finset.mem_insert_self _ _, hB⟩, ?_⟩
    rw [hS_eq, Finset.erase_insert hxT]

private lemma upRT_upR_apply (B : Finset α) (r : ℕ) (T T' : lev α r) :
    ((upR α B r)ᵀ * upR α B r) T T' =
      if T = T' then ((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B T : ℝ)
      else if (T.1 ∪ T'.1).card = r + 1 ∧ T.1 ∩ B = T'.1 ∩ B then 1 else 0 := by
  have e0 : ((upR α B r)ᵀ * upR α B r) T T' =
      ∑ S : lev α (r + 1),
        if (T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) B) ∧ (T'.1 ⊆ S.1 ∧ Disjoint (S.1 \ T'.1) B)
        then (1 : ℝ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, upR_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp_all
  rw [e0]
  by_cases hT : T = T'
  · subst hT
    simp only [eq_self, ↓reduceIte, and_self]
    rw [sum_lev_boole (r + 1) (fun S => T.1 ⊆ S ∧ Disjoint (S \ T.1) B), card_insert_outside B T]
    have hle : uCard B T ≤ Fintype.card α - B.card := by
      unfold uCard
      have hsub : T.1 \ B ⊆ Finset.univ \ B := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hc
      exact hc
    rw [Nat.cast_sub hle]
  · simp only [hT, ↓reduceIte]
    have hne_ge : r + 1 ≤ (T.1 ∪ T'.1).card := by
      by_contra hlt
      have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : T.1 ⊆ T.1 ∪ T'.1)
        (by have := T.2; omega)
      have h2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : T'.1 ⊆ T.1 ∪ T'.1)
        (by have := T'.2; omega)
      exact hT (Subtype.ext (h1.trans h2.symm))
    by_cases hc : (T.1 ∪ T'.1).card = r + 1 ∧ T.1 ∩ B = T'.1 ∩ B
    · simp only [hc]
      let U : lev α (r + 1) := ⟨T.1 ∪ T'.1, hc.1⟩
      rw [Finset.sum_eq_single U]
      · have hd1 : Disjoint ((T.1 ∪ T'.1) \ T.1) B := by
          rw [Finset.disjoint_left]
          intro x hx hxB
          rw [Finset.mem_sdiff, Finset.mem_union] at hx
          have hxT' : x ∈ T'.1 := hx.1.resolve_left hx.2
          have : x ∈ T.1 ∩ B := by rw [hc.2]; exact Finset.mem_inter.mpr ⟨hxT', hxB⟩
          exact hx.2 (Finset.mem_inter.mp this).1
        have hd2 : Disjoint ((T.1 ∪ T'.1) \ T'.1) B := by
          rw [Finset.disjoint_left]
          intro x hx hxB
          rw [Finset.mem_sdiff, Finset.mem_union] at hx
          have hxT : x ∈ T.1 := hx.1.resolve_right hx.2
          have : x ∈ T'.1 ∩ B := by rw [← hc.2]; exact Finset.mem_inter.mpr ⟨hxT, hxB⟩
          exact hx.2 (Finset.mem_inter.mp this).1
        simp only [U, Finset.subset_union_left, Finset.subset_union_right, hd1, hd2, and_self,
          ↓reduceIte]
      · intro S _ hSU
        refine ite_eq_right_iff.mpr fun h => absurd ?_ hSU
        have hun : T.1 ∪ T'.1 ⊆ S.1 := Finset.union_subset h.1.1 h.2.1
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hun (by rw [S.2, hc.1])).symm
      · intro h; exact absurd (Finset.mem_univ U) h
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun S _ => ite_eq_right_iff.mpr fun h => absurd ?_ hc
      have hun : T.1 ∪ T'.1 ⊆ S.1 := Finset.union_subset h.1.1 h.2.1
      have hcard : (T.1 ∪ T'.1).card = r + 1 := by
        have := Finset.card_le_card hun; rw [S.2] at this; omega
      have h1 := (upR_preserves_inter B h.1.1 h.1.2).1
      have h2 := (upR_preserves_inter B h.2.1 h.2.2).1
      exact ⟨hcard, h1.symm.trans h2⟩

private lemma upR_upRT_apply (B : Finset α) (r : ℕ) (S S' : lev α (r + 1)) :
    (upR α B r * (upR α B r)ᵀ) S S' =
      if S = S' then (uCard B S : ℝ)
      else if (S.1 ∩ S'.1).card = r ∧ S.1 ∩ B = S'.1 ∩ B then 1 else 0 := by
  have e0 : (upR α B r * (upR α B r)ᵀ) S S' =
      ∑ T : lev α r,
        if (T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) B) ∧ (T.1 ⊆ S'.1 ∧ Disjoint (S'.1 \ T.1) B)
        then (1 : ℝ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, upR_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp_all
  rw [e0]
  by_cases hS : S = S'
  · subst hS
    simp only [eq_self, ↓reduceIte, and_self]
    rw [sum_lev_boole r (fun T => T ⊆ S.1 ∧ Disjoint (S.1 \ T) B), card_erase_outside B S]
  · simp only [hS, ↓reduceIte]
    have hne_le : (S.1 ∩ S'.1).card ≤ r := by
      by_contra hgt
      have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : S.1 ∩ S'.1 ⊆ S.1)
        (by have := S.2; omega)
      have h2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S.1 ∩ S'.1 ⊆ S'.1)
        (by have := S'.2; omega)
      exact hS (Subtype.ext (h1.symm.trans h2))
    by_cases hc : (S.1 ∩ S'.1).card = r ∧ S.1 ∩ B = S'.1 ∩ B
    · simp only [hc]
      let V : lev α r := ⟨S.1 ∩ S'.1, hc.1⟩
      rw [Finset.sum_eq_single V]
      · have hd1 : Disjoint (S.1 \ (S.1 ∩ S'.1)) B := by
          rw [Finset.disjoint_left]
          intro x hx hxB
          rw [Finset.mem_sdiff, Finset.mem_inter] at hx
          have : x ∈ S'.1 ∩ B := by rw [← hc.2]; exact Finset.mem_inter.mpr ⟨hx.1, hxB⟩
          exact hx.2 ⟨hx.1, (Finset.mem_inter.mp this).1⟩
        have hd2 : Disjoint (S'.1 \ (S.1 ∩ S'.1)) B := by
          rw [Finset.disjoint_left]
          intro x hx hxB
          rw [Finset.mem_sdiff, Finset.mem_inter] at hx
          have : x ∈ S.1 ∩ B := by rw [hc.2]; exact Finset.mem_inter.mpr ⟨hx.1, hxB⟩
          exact hx.2 ⟨(Finset.mem_inter.mp this).1, hx.1⟩
        simp only [V, Finset.inter_subset_left, Finset.inter_subset_right, hd1, hd2, and_self,
          ↓reduceIte]
      · intro T _ hTV
        refine ite_eq_right_iff.mpr fun h => absurd ?_ hTV
        have hint : T.1 ⊆ S.1 ∩ S'.1 := Finset.subset_inter h.1.1 h.2.1
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hint (by rw [T.2, hc.1]))
      · intro h; exact absurd (Finset.mem_univ V) h
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun T _ => ite_eq_right_iff.mpr fun h => absurd ?_ hc
      have hint : T.1 ⊆ S.1 ∩ S'.1 := Finset.subset_inter h.1.1 h.2.1
      have hcard : (S.1 ∩ S'.1).card = r := by
        have := Finset.card_le_card hint; rw [T.2] at this; omega
      have h1 := (upR_preserves_inter B h.1.1 h.1.2).1
      have h2 := (upR_preserves_inter B h.2.1 h.2.2).1
      exact ⟨hcard, h1.trans h2.symm⟩

theorem upRT_upR_zero (B : Finset α) :
    (upR α B 0)ᵀ * upR α B 0 = ((Fintype.card α - B.card : ℕ) : ℝ) • 1 := by
  ext T T'
  rw [upRT_upR_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hTT : T = T' := Subtype.ext (by rw [Finset.card_eq_zero.mp T.2, Finset.card_eq_zero.mp T'.2])
  subst hTT
  have hu : uCard B T = 0 := by
    unfold uCard; rw [Finset.card_eq_zero.mp T.2]; simp
  simp [hu]

theorem upRT_upR_comm (B : Finset α) (r : ℕ) :
    (upR α B (r + 1))ᵀ * upR α B (r + 1) - upR α B r * (upR α B r)ᵀ =
      Matrix.diagonal fun S => ((Fintype.card α - B.card : ℕ) : ℝ) - 2 * (uCard B S : ℝ) := by
  ext S S'
  rw [Matrix.sub_apply, upRT_upR_apply, upR_upRT_apply, Matrix.diagonal_apply]
  have h := Finset.card_union_add_card_inter S.1 S'.1
  have hS := S.2; have hS' := S'.2
  by_cases hSS : S = S'
  · subst hSS; simp only [eq_self, ↓reduceIte]; ring
  · simp only [hSS, ↓reduceIte]
    split_ifs with h1 h2 h2
    · ring
    · exfalso; exact h2 ⟨by omega, h1.2⟩
    · exfalso; exact h1 ⟨by omega, h2.2⟩
    · ring

theorem upR_upB_comm (B : Finset α) (r : ℕ) :
    upR α B (r + 1) * upB α B r = upB α B (r + 1) * upR α B r := by
  ext S T
  simp only [Matrix.mul_apply, upR_apply, upB_apply]
  have hl : (∑ U : lev α (r + 1),
      (if U.1 ⊆ S.1 ∧ Disjoint (S.1 \ U.1) B then (1 : ℝ) else 0) *
      (if T.1 ⊆ U.1 ∧ U.1 \ T.1 ⊆ B then 1 else 0)) =
      (((Finset.univ : Finset (Finset α)).filter
        (fun U => U.card = r + 1 ∧ U ⊆ S.1 ∧ T.1 ⊆ U ∧ Disjoint (S.1 \ U) B ∧ U \ T.1 ⊆ B)).card : ℝ) := by
    rw [← sum_lev_boole (r + 1)]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp_all
  have hr : (∑ U : lev α (r + 1),
      (if U.1 ⊆ S.1 ∧ S.1 \ U.1 ⊆ B then (1 : ℝ) else 0) *
      (if T.1 ⊆ U.1 ∧ Disjoint (U.1 \ T.1) B then 1 else 0)) =
      (((Finset.univ : Finset (Finset α)).filter
        (fun U => U.card = r + 1 ∧ U ⊆ S.1 ∧ T.1 ⊆ U ∧ S.1 \ U ⊆ B ∧ Disjoint (U \ T.1) B)).card : ℝ) := by
    rw [← sum_lev_boole (r + 1)]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp_all
  rw [hl, hr]
  congr 1
  -- Involution U ↦ T.1 ∪ (S.1 \ U) swaps the two intermediate sets!
  refine Finset.card_nbij' (fun U => T.1 ∪ (S.1 \ U)) (fun U => T.1 ∪ (S.1 \ U)) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    obtain ⟨hc, hUS, hTU, hdisj, hB⟩ := hU
    have hdTU : Disjoint T.1 (S.1 \ U) :=
      Finset.disjoint_left.mpr fun a haT haSU => (Finset.mem_sdiff.mp haSU).2 (hTU haT)
    have hcard : (T.1 ∪ (S.1 \ U)).card = r + 1 := by
      rw [Finset.card_union_of_disjoint hdTU]
      have h1 := Finset.card_sdiff_add_card_eq_card hUS
      have hS := S.2; have hT := T.2; omega
    have hsubS : T.1 ∪ (S.1 \ U) ⊆ S.1 := Finset.union_subset (hTU.trans hUS) Finset.sdiff_subset
    have hsdiff1 : S.1 \ (T.1 ∪ (S.1 \ U)) = U \ T.1 := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
      constructor
      · rintro ⟨haS, haT, h⟩; exact ⟨h haS, haT⟩
      · rintro ⟨haU, haT⟩; exact ⟨hUS haU, haT, fun _ => haU⟩
    have hsdiff2 : (T.1 ∪ (S.1 \ U)) \ T.1 = S.1 \ U := by
      rw [Finset.union_sdiff_cancel_left hdTU]
    rw [hsdiff1, hsdiff2]
    exact ⟨hcard, hsubS, Finset.subset_union_left, hB, hdisj⟩
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    obtain ⟨hc, hUS, hTU, hB, hdisj⟩ := hU
    have hdTU : Disjoint T.1 (S.1 \ U) :=
      Finset.disjoint_left.mpr fun a haT haSU => (Finset.mem_sdiff.mp haSU).2 (hTU haT)
    have hcard : (T.1 ∪ (S.1 \ U)).card = r + 1 := by
      rw [Finset.card_union_of_disjoint hdTU]
      have h1 := Finset.card_sdiff_add_card_eq_card hUS
      have hS := S.2; have hT := T.2; omega
    have hsubS : T.1 ∪ (S.1 \ U) ⊆ S.1 := Finset.union_subset (hTU.trans hUS) Finset.sdiff_subset
    have hsdiff1 : S.1 \ (T.1 ∪ (S.1 \ U)) = U \ T.1 := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
      constructor
      · rintro ⟨haS, haT, h⟩; exact ⟨h haS, haT⟩
      · rintro ⟨haU, haT⟩; exact ⟨hUS haU, haT, fun _ => haU⟩
    have hsdiff2 : (T.1 ∪ (S.1 \ U)) \ T.1 = S.1 \ U := by
      rw [Finset.union_sdiff_cancel_left hdTU]
    rw [hsdiff1, hsdiff2]
    exact ⟨hcard, hsubS, Finset.subset_union_left, hdisj, hB⟩
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    obtain ⟨_, hUS, hTU, _, _⟩ := hU
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not]
    constructor
    · rintro (haT | ⟨haS, _, h⟩)
      · exact hTU haT
      · exact h haS
    · intro haU
      by_cases haT : a ∈ T.1
      · exact Or.inl haT
      · exact Or.inr ⟨hUS haU, haT, fun _ => haU⟩
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    obtain ⟨_, hUS, hTU, _, _⟩ := hU
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not]
    constructor
    · rintro (haT | ⟨haS, _, h⟩)
      · exact hTU haT
      · exact h haS
    · intro haU
      by_cases haT : a ∈ T.1
      · exact Or.inl haT
      · exact Or.inr ⟨hUS haU, haT, fun _ => haU⟩

theorem upRT_upB_comm (B : Finset α) (r : ℕ) :
    (upR α B (r + 1))ᵀ * upB α B (r + 1) = upB α B r * (upR α B r)ᵀ := by
  ext S T
  simp only [Matrix.mul_apply, Matrix.transpose_apply, upR_apply, upB_apply]
  have eL : (∑ W : lev α (r + 2),
      (if S.1 ⊆ W.1 ∧ Disjoint (W.1 \ S.1) B then (1 : ℝ) else 0) *
      (if T.1 ⊆ W.1 ∧ W.1 \ T.1 ⊆ B then 1 else 0)) =
      ∑ W : lev α (r + 2),
        if (S.1 ⊆ W.1 ∧ Disjoint (W.1 \ S.1) B) ∧ (T.1 ⊆ W.1 ∧ W.1 \ T.1 ⊆ B) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun W _ => by split_ifs <;> simp_all
  have eR : (∑ V : lev α r,
      (if V.1 ⊆ S.1 ∧ S.1 \ V.1 ⊆ B then (1 : ℝ) else 0) *
      (if V.1 ⊆ T.1 ∧ Disjoint (T.1 \ V.1) B then 1 else 0)) =
      ∑ V : lev α r,
        if (V.1 ⊆ S.1 ∧ S.1 \ V.1 ⊆ B) ∧ (V.1 ⊆ T.1 ∧ Disjoint (T.1 \ V.1) B) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun V _ => by split_ifs <;> simp_all
  rw [eL, eR]
  by_cases hST : S = T
  · subst hST
    have hL0 : ∀ W : lev α (r + 2),
        ¬ ((S.1 ⊆ W.1 ∧ Disjoint (W.1 \ S.1) B) ∧ (S.1 ⊆ W.1 ∧ W.1 \ S.1 ⊆ B)) := by
      rintro W ⟨⟨hSW, hd⟩, ⟨_, hB⟩⟩
      obtain ⟨x, hx, _, _⟩ := sdiff_eq_singleton_of_subset hSW
      rw [hx, Finset.disjoint_singleton_left] at hd
      rw [hx, Finset.singleton_subset_iff] at hB
      exact hd hB
    have hR0 : ∀ V : lev α r,
        ¬ ((V.1 ⊆ S.1 ∧ S.1 \ V.1 ⊆ B) ∧ (V.1 ⊆ S.1 ∧ Disjoint (S.1 \ V.1) B)) := by
      rintro V ⟨⟨hVS, hB⟩, ⟨_, hd⟩⟩
      obtain ⟨x, hx, _, _⟩ := sdiff_eq_singleton_of_subset hVS
      rw [hx, Finset.disjoint_singleton_left] at hd
      rw [hx, Finset.singleton_subset_iff] at hB
      exact hd hB
    simp only [hL0, hR0, ↓reduceIte, Finset.sum_const_zero]
  · have hcu := Finset.card_union_add_card_inter S.1 T.1
    have hS2 := S.2; have hT2 := T.2
    have hge : r + 2 ≤ (S.1 ∪ T.1).card := by
      by_contra hlt
      have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : S.1 ⊆ S.1 ∪ T.1) (by omega)
      have h2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : T.1 ⊆ S.1 ∪ T.1) (by omega)
      exact hST (Subtype.ext (h1.trans h2.symm))
    have hsd1 : (S.1 ∪ T.1) \ S.1 = T.1 \ (S.1 ∩ T.1) := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    have hsd2 : (S.1 ∪ T.1) \ T.1 = S.1 \ (S.1 ∩ T.1) := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    by_cases hc : (S.1 ∪ T.1).card = r + 2 ∧ Disjoint (T.1 \ (S.1 ∩ T.1)) B ∧ S.1 \ (S.1 ∩ T.1) ⊆ B
    · have hci : (S.1 ∩ T.1).card = r := by omega
      let W0 : lev α (r + 2) := ⟨S.1 ∪ T.1, hc.1⟩
      let V0 : lev α r := ⟨S.1 ∩ T.1, hci⟩
      have hL1 : (∑ W : lev α (r + 2),
          if (S.1 ⊆ W.1 ∧ Disjoint (W.1 \ S.1) B) ∧ (T.1 ⊆ W.1 ∧ W.1 \ T.1 ⊆ B) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single W0]
        · simp only [W0, Finset.subset_union_left, Finset.subset_union_right, hsd1, hsd2, hc.2.1,
            hc.2.2, and_self, ↓reduceIte]
        · intro W _ hW
          refine ite_eq_right_iff.mpr fun h => absurd ?_ hW
          have hun : S.1 ∪ T.1 ⊆ W.1 := Finset.union_subset h.1.1 h.2.1
          exact Subtype.ext (Finset.eq_of_subset_of_card_le hun (by rw [W.2, hc.1])).symm
        · intro h; exact absurd (Finset.mem_univ W0) h
      have hR1 : (∑ V : lev α r,
          if (V.1 ⊆ S.1 ∧ S.1 \ V.1 ⊆ B) ∧ (V.1 ⊆ T.1 ∧ Disjoint (T.1 \ V.1) B) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single V0]
        · simp only [V0, Finset.inter_subset_left, Finset.inter_subset_right, hc.2.1, hc.2.2,
            and_self, ↓reduceIte]
        · intro V _ hV
          refine ite_eq_right_iff.mpr fun h => absurd ?_ hV
          have hint : V.1 ⊆ S.1 ∩ T.1 := Finset.subset_inter h.1.1 h.2.1
          exact Subtype.ext (Finset.eq_of_subset_of_card_le hint (by rw [V.2, hci]))
        · intro h; exact absurd (Finset.mem_univ V0) h
      rw [hL1, hR1]
    · have hL0 : (∑ W : lev α (r + 2),
          if (S.1 ⊆ W.1 ∧ Disjoint (W.1 \ S.1) B) ∧ (T.1 ⊆ W.1 ∧ W.1 \ T.1 ⊆ B) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun W _ => ite_eq_right_iff.mpr fun h => absurd ?_ hc
        have hun : S.1 ∪ T.1 ⊆ W.1 := Finset.union_subset h.1.1 h.2.1
        have hW : W.1 = S.1 ∪ T.1 := (Finset.eq_of_subset_of_card_le hun (by rw [W.2]; omega)).symm
        have hcard : (S.1 ∪ T.1).card = r + 2 := by rw [← hW, W.2]
        rw [hW, hsd1, hsd2] at h
        exact ⟨hcard, h.1.2, h.2.2⟩
      have hR0 : (∑ V : lev α r,
          if (V.1 ⊆ S.1 ∧ S.1 \ V.1 ⊆ B) ∧ (V.1 ⊆ T.1 ∧ Disjoint (T.1 \ V.1) B) then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun V _ => ite_eq_right_iff.mpr fun h => absurd ?_ hc
        have hint : V.1 ⊆ S.1 ∩ T.1 := Finset.subset_inter h.1.1 h.2.1
        have hle_i : (S.1 ∩ T.1).card ≤ r := by omega
        have hV : V.1 = S.1 ∩ T.1 := Finset.eq_of_subset_of_card_le hint (by rw [V.2]; omega)
        have hcard : (S.1 ∪ T.1).card = r + 2 := by
          have : (S.1 ∩ T.1).card = r := by rw [← hV, V.2]
          omega
        rw [hV] at h
        exact ⟨hcard, h.2.2, h.1.2⟩
      rw [hL0, hR0]

/-! ### Level-independent `R`-Laplacian `LapR` and its exact annihilating polynomial -/

/-- Level-independent `R`-Laplacian on `lev α r`:
`LapR 0 = 0`, `LapR (r+1) = diag(u(S) (M - u(S) + 1)) - upR r * (upR r)ᵀ`, where `M = |α| - |B|`. -/
noncomputable def LapR (α : Type*) [Fintype α] [DecidableEq α] (B : Finset α) :
    (r : ℕ) → Matrix (lev α r) (lev α r) ℝ
  | 0 => 0
  | r + 1 =>
      Matrix.diagonal (fun S => (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) -
        upR α B r * (upR α B r)ᵀ

theorem LapR_symm (B : Finset α) : ∀ r, (LapR α B r)ᵀ = LapR α B r
  | 0 => by simp [LapR]
  | r + 1 => by
      simp only [LapR, Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose]

theorem LapR_upR (B : Finset α) (r : ℕ) :
    LapR α B (r + 1) * upR α B r = upR α B r * LapR α B r := by
  have hshift :
      Matrix.diagonal (fun S : lev α (r + 1) =>
        (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) * upR α B r =
      upR α B r * Matrix.diagonal (fun T : lev α r =>
        ((uCard B T : ℝ) + 1) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B T : ℝ))) := by
    ext S T
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, upR_apply]
    by_cases h : T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) B
    · have hu := (upR_preserves_inter B h.1 h.2).2
      simp only [h, hu]; push_cast; ring
    · simp only [h, ↓reduceIte, mul_zero, zero_mul]
  cases r with
  | zero =>
    show (Matrix.diagonal _ - upR α B 0 * (upR α B 0)ᵀ) * upR α B 0 = upR α B 0 * 0
    rw [Matrix.sub_mul, hshift, Matrix.mul_assoc, upRT_upR_zero B, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_zero]
    ext S T
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    have hu : uCard B T = 0 := by
      unfold uCard; rw [Finset.card_eq_zero.mp T.2]; simp
    simp [hu]; ring
  | succ r =>
    show (Matrix.diagonal _ - upR α B (r + 1) * (upR α B (r + 1))ᵀ) * upR α B (r + 1) =
      upR α B (r + 1) * (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ)
    rw [Matrix.sub_mul, hshift, Matrix.mul_assoc]
    have hcomm := upRT_upR_comm B r
    have heq : (upR α B (r + 1))ᵀ * upR α B (r + 1) =
        upR α B r * (upR α B r)ᵀ +
          Matrix.diagonal (fun T : lev α (r + 1) =>
            ((Fintype.card α - B.card : ℕ) : ℝ) - 2 * (uCard B T : ℝ)) :=
      sub_eq_iff_eq_add'.mp hcomm
    rw [heq, Matrix.mul_add, Matrix.mul_sub]
    have hdiag :
        Matrix.diagonal (fun T : lev α (r + 1) =>
          ((uCard B T : ℝ) + 1) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B T : ℝ))) -
        Matrix.diagonal (fun T : lev α (r + 1) =>
          ((Fintype.card α - B.card : ℕ) : ℝ) - 2 * (uCard B T : ℝ)) =
        Matrix.diagonal (fun T : lev α (r + 1) =>
          (uCard B T : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B T : ℝ) + 1)) := by
      ext T T'
      rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [← hdiag, Matrix.mul_sub]
    abel

theorem LapR_upB (B : Finset α) (r : ℕ) :
    LapR α B (r + 1) * upB α B r = upB α B r * LapR α B r := by
  have hdiag :
      Matrix.diagonal (fun S : lev α (r + 1) =>
        (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) * upB α B r =
      upB α B r * Matrix.diagonal (fun T : lev α r =>
        (uCard B T : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B T : ℝ) + 1)) := by
    ext S T
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, upB_apply]
    by_cases h : T.1 ⊆ S.1 ∧ S.1 \ T.1 ⊆ B
    · have hu := (upB_shifts_inter B h.1 h.2).2.1
      simp only [h, hu]; ring
    · simp only [h, ↓reduceIte, mul_zero, zero_mul]
  cases r with
  | zero =>
    show (Matrix.diagonal _ - upR α B 0 * (upR α B 0)ᵀ) * upB α B 0 = upB α B 0 * 0
    rw [Matrix.sub_mul, hdiag, Matrix.mul_zero]
    have hD0 : Matrix.diagonal (fun T : lev α 0 =>
        (uCard B T : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B T : ℝ) + 1)) = 0 := by
      ext T T'
      rw [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h
      · have hu : uCard B T = 0 := by unfold uCard; rw [Finset.card_eq_zero.mp T.2]; simp
        simp [hu]
      · rfl
    have hRB0 : (upR α B 0)ᵀ * upB α B 0 = 0 := by
      ext T T'
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [Matrix.transpose_apply, upR_apply, upB_apply]
      have hT : T.1 = ∅ := Finset.card_eq_zero.mp T.2
      have hT' : T'.1 = ∅ := Finset.card_eq_zero.mp T'.2
      have hTT : T = T' := Subtype.ext (hT.trans hT'.symm)
      subst hTT
      split_ifs with h1 h2
      · exfalso
        obtain ⟨x, hx, _, _⟩ := sdiff_eq_singleton_of_subset h1.1
        rw [hx, Finset.disjoint_singleton_left] at h1
        rw [hx, Finset.singleton_subset_iff] at h2
        exact h1.2 h2.2
      · simp
      · simp
      · simp
    rw [hD0, Matrix.mul_zero, Matrix.mul_assoc, hRB0, Matrix.mul_zero, sub_self]
  | succ r =>
    show (Matrix.diagonal _ - upR α B (r + 1) * (upR α B (r + 1))ᵀ) * upB α B (r + 1) =
      upB α B (r + 1) * (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ)
    rw [Matrix.sub_mul, Matrix.mul_sub, hdiag]
    congr 1
    calc upR α B (r + 1) * (upR α B (r + 1))ᵀ * upB α B (r + 1)
        = upR α B (r + 1) * ((upR α B (r + 1))ᵀ * upB α B (r + 1)) := Matrix.mul_assoc _ _ _
      _ = upR α B (r + 1) * (upB α B r * (upR α B r)ᵀ) := by rw [upRT_upB_comm]
      _ = (upR α B (r + 1) * upB α B r) * (upR α B r)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (upB α B (r + 1) * upR α B r) * (upR α B r)ᵀ := by rw [upR_upB_comm]
      _ = upB α B (r + 1) * (upR α B r * (upR α B r)ᵀ) := Matrix.mul_assoc _ _ _

theorem LapR_upRT (B : Finset α) (r : ℕ) :
    LapR α B r * (upR α B r)ᵀ = (upR α B r)ᵀ * LapR α B (r + 1) := by
  have h := congrArg Matrix.transpose (LapR_upR B r)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, LapR_symm, LapR_symm] at h
  exact h.symm

theorem LapR_upBT (B : Finset α) (r : ℕ) :
    LapR α B r * (upB α B r)ᵀ = (upB α B r)ᵀ * LapR α B (r + 1) := by
  have h := congrArg Matrix.transpose (LapR_upB B r)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, LapR_symm, LapR_symm] at h
  exact h.symm

theorem LapR_comm_johnson (B : Finset α) (r : ℕ) :
    LapR α B (r + 1) * johnson α (r + 1) = johnson α (r + 1) * LapR α B (r + 1) := by
  have hU : LapR α B (r + 1) * up α r = up α r * LapR α B r := by
    rw [up_eq_upB_add_upR B r, Matrix.mul_add, Matrix.add_mul, LapR_upB, LapR_upR]
  have hUT : LapR α B r * (up α r)ᵀ = (up α r)ᵀ * LapR α B (r + 1) := by
    have h := congrArg Matrix.transpose hU
    rw [Matrix.transpose_mul, Matrix.transpose_mul, LapR_symm, LapR_symm] at h
    exact h.symm
  rw [johnson_eq α r, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  congr 1
  calc LapR α B (r + 1) * (up α r * (up α r)ᵀ)
      = (LapR α B (r + 1) * up α r) * (up α r)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (up α r * LapR α B r) * (up α r)ᵀ := by rw [hU]
    _ = up α r * (LapR α B r * (up α r)ᵀ) := Matrix.mul_assoc _ _ _
    _ = up α r * ((up α r)ᵀ * LapR α B (r + 1)) := by rw [hUT]
    _ = up α r * (up α r)ᵀ * LapR α B (r + 1) := (Matrix.mul_assoc _ _ _).symm

theorem LapR_comm_gradeG (B : Finset α) (r t : ℕ) :
    LapR α B r * gradeG α B r t = gradeG α B r t * LapR α B r := by
  cases r with
  | zero => simp [LapR]
  | succ r =>
    show (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ) * gradeG α B (r + 1) t =
      gradeG α B (r + 1) t * (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ)
    rw [Matrix.sub_mul, Matrix.mul_sub]
    congr 1
    · unfold gradeG
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext S; ring
    · calc upR α B r * (upR α B r)ᵀ * gradeG α B (r + 1) t
          = upR α B r * ((upR α B r)ᵀ * gradeG α B (r + 1) t) := Matrix.mul_assoc _ _ _
        _ = upR α B r * (gradeG α B r t * (upR α B r)ᵀ) := by rw [upRT_gradeG]
        _ = (upR α B r * gradeG α B r t) * (upR α B r)ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = (gradeG α B (r + 1) t * upR α B r) * (upR α B r)ᵀ := by rw [upR_gradeG]
        _ = gradeG α B (r + 1) t * (upR α B r * (upR α B r)ᵀ) := Matrix.mul_assoc _ _ _

private lemma aeval_intertwine {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B' : Matrix n n ℝ) (U : Matrix m n ℝ)
    (h : A * U = U * B') (p : ℝ[X]) :
    aeval A p * U = U * aeval B' p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- Exact annihilating polynomial of `LapR α B r` on grade `t ≤ r`:
the roots `betaR (|α| - |B|) b = b (M + 1 - b)` (`0 ≤ b ≤ r - t`) are level-independent! -/
theorem annih_LapR (B : Finset α) :
    ∀ (r t : ℕ), t ≤ r →
      aeval (LapR α B r)
        (∏ b ∈ Finset.range (r - t + 1), (X - C (betaR (Fintype.card α - B.card) b))) *
        gradeG α B r t = 0
  | 0, t, ht => by
    have ht0 : t = 0 := by omega
    subst ht0
    simp [LapR, betaR]
  | r + 1, t, ht => by
    by_cases htr : t = r + 1
    · subst htr
      have hsub : r + 1 - (r + 1) + 1 = 1 := by omega
      rw [hsub, Finset.prod_range_one]
      have hb0 : betaR (Fintype.card α - B.card) 0 = 0 := by simp [betaR]
      rw [hb0, C_0, sub_zero, aeval_X]
      -- On grade r+1, uCard = 0, so both diag and upR*upRᵀ vanish!
      show (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ) * gradeG α B (r + 1) (r + 1) = 0
      rw [Matrix.sub_mul]
      have hD : Matrix.diagonal (fun S : lev α (r + 1) =>
          (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) *
          gradeG α B (r + 1) (r + 1) = 0 := by
        unfold gradeG
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
        congr 1; funext S
        split_ifs with h
        · have hu : uCard B S = 0 := by have := uCard_add_inter_card B S; omega
          simp [hu]
        · simp
      have hU : (upR α B r)ᵀ * gradeG α B (r + 1) (r + 1) = 0 := by
        ext T S
        unfold gradeG
        rw [Matrix.mul_diagonal, Matrix.transpose_apply, upR_apply, Matrix.zero_apply]
        split_ifs with h1 h2
        · exfalso
          have hu := (upR_preserves_inter B h1.1 h1.2).2
          have := uCard_add_inter_card B S; omega
        · simp
        · simp
        · simp
      rw [hD, Matrix.mul_assoc, hU, Matrix.mul_zero, sub_zero]
    · have htr' : t ≤ r := by omega
      have hsub : r + 1 - t + 1 = (r - t + 1) + 1 := by omega
      rw [hsub, Finset.prod_range_succ, map_mul, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_assoc]
      -- On grade t of level r+1, uCard = r - t + 1, so (LapR - betaR(u) I) * gradeG = -(upR * upRᵀ) * gradeG!
      have hstep :
          (LapR α B (r + 1) - betaR (Fintype.card α - B.card) (r - t + 1) • 1) *
            gradeG α B (r + 1) t =
          -(upR α B r * (upR α B r)ᵀ * gradeG α B (r + 1) t) := by
        show (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ -
            betaR (Fintype.card α - B.card) (r - t + 1) • 1) * gradeG α B (r + 1) t = _
        have hdiag_cancel :
            (Matrix.diagonal (fun S : lev α (r + 1) =>
              (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) -
              betaR (Fintype.card α - B.card) (r - t + 1) • 1) * gradeG α B (r + 1) t = 0 := by
          unfold gradeG
          rw [Matrix.sub_mul, Matrix.diagonal_mul_diagonal, Matrix.smul_mul, Matrix.one_mul]
          ext S S'
          rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.diagonal_apply,
            Matrix.zero_apply, smul_eq_mul]
          split_ifs with h1 h2
          · have hu : uCard B S = r - t + 1 := by have := uCard_add_inter_card B S; omega
            rw [hu]; unfold betaR; ring
          · ring
          · ring
        calc (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ -
              betaR (Fintype.card α - B.card) (r - t + 1) • 1) * gradeG α B (r + 1) t
            = (Matrix.diagonal _ - betaR (Fintype.card α - B.card) (r - t + 1) • 1) *
                gradeG α B (r + 1) t -
              upR α B r * (upR α B r)ᵀ * gradeG α B (r + 1) t := by
                simp only [Matrix.sub_mul]; abel
          _ = -(upR α B r * (upR α B r)ᵀ * gradeG α B (r + 1) t) := by
                rw [hdiag_cancel, zero_sub]
      rw [hstep, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        aeval_intertwine (LapR α B (r + 1)) (LapR α B r) (upR α B r) (LapR_upR B r),
        Matrix.mul_assoc, Matrix.mul_assoc, upRT_gradeG B r t, ← Matrix.mul_assoc,
        Matrix.mul_assoc (upR α B r), ← Matrix.mul_assoc (aeval (LapR α B r) _),
        annih_LapR B r t htr', Matrix.zero_mul, Matrix.mul_zero, neg_zero]

theorem annih_LapR_full (B : Finset α) (r : ℕ) :
    aeval (LapR α B r)
      (∏ b ∈ Finset.range (r + 1), (X - C (betaR (Fintype.card α - B.card) b))) = 0 := by
  have h1 : aeval (LapR α B r)
      (∏ b ∈ Finset.range (r + 1), (X - C (betaR (Fintype.card α - B.card) b))) *
      (∑ t ∈ Finset.range (r + 1), gradeG α B r t) = 0 := by
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t ≤ r := by have := Finset.mem_range.mp ht; omega
    have hsub : Finset.range (r - t + 1) ⊆ Finset.range (r + 1) :=
      Finset.range_mono (by omega)
    have hdvd : (∏ b ∈ Finset.range (r - t + 1), (X - C (betaR (Fintype.card α - B.card) b))) ∣
        (∏ b ∈ Finset.range (r + 1), (X - C (betaR (Fintype.card α - B.card) b))) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_comm, map_mul, Matrix.mul_assoc, annih_LapR B r t ht', Matrix.mul_zero]
  rw [gradeG_sum B r, Matrix.mul_one] at h1
  exact h1

theorem betaR_injOn (M K : ℕ) (hM : 2 * K ≤ M) :
    Set.InjOn (betaR M) (Finset.range (K + 1)) := by
  intro i hi j hj hij
  have hi' : i < K + 1 := Finset.mem_range.mp hi
  have hj' : j < K + 1 := Finset.mem_range.mp hj
  have h0 : ((i : ℝ) - j) * ((M : ℝ) + 1 - i - j) = 0 := by
    unfold betaR at hij; linear_combination hij
  have hpos : (0 : ℝ) < (M : ℝ) + 1 - i - j := by
    have : (i : ℝ) + j ≤ M := by exact_mod_cast (by omega : i + j ≤ M)
    linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · linarith

/-! ### Generic Lagrange spectral projectors (zero spectral theory!) -/

section LagrangeProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lagrange idempotent `P_i = aeval A (Lagrange.basis s f i)`. -/
noncomputable def lagrangeProj (A : Matrix ι ι ℝ) (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) :
    Matrix ι ι ℝ :=
  aeval A (Lagrange.basis s f i)

lemma aeval_transpose_symm (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (p : ℝ[X]) :
    (aeval A p)ᵀ = aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.transpose_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.transpose_smul]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.transpose_mul, hA, ih, ← pow_succ, pow_succ']

theorem lagrangeProj_symm (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) :
    (lagrangeProj A s f i)ᵀ = lagrangeProj A s f i :=
  aeval_transpose_symm A hA _

theorem lagrangeProj_comm (A M : Matrix ι ι ℝ) (hAM : A * M = M * A)
    (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) :
    lagrangeProj A s f i * M = M * lagrangeProj A s f i :=
  aeval_intertwine A A M hAM _

private lemma prod_X_sub_dvd_of_roots (s : Finset ℕ) (f : ℕ → ℝ) (hinj : Set.InjOn f s)
    (p : ℝ[X]) (hp : ∀ j ∈ s, p.eval (f j) = 0) :
    (∏ j ∈ s, (X - C (f j))) ∣ p := by
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i hi j hj hij
    have hfi : f i ≠ f j := fun h => hij (hinj hi hj h)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hfi))
  · intro j hj
    exact Polynomial.dvd_iff_isRoot.mpr (hp j hj)

theorem lagrangeProj_aeval_zero_of_roots (A : Matrix ι ι ℝ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn f s) (hann : aeval A (∏ j ∈ s, (X - C (f j))) = 0)
    (p : ℝ[X]) (hp : ∀ j ∈ s, p.eval (f j) = 0) :
    aeval A p = 0 := by
  obtain ⟨q, hq⟩ := prod_X_sub_dvd_of_roots s f hinj p hp
  rw [hq, map_mul, hann, Matrix.zero_mul]

theorem lagrangeProj_mul_self (A : Matrix ι ι ℝ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn f s) (hann : aeval A (∏ j ∈ s, (X - C (f j))) = 0)
    {i : ℕ} (hi : i ∈ s) :
    lagrangeProj A s f i * lagrangeProj A s f i = lagrangeProj A s f i := by
  have h0 : aeval A (Lagrange.basis s f i * Lagrange.basis s f i - Lagrange.basis s f i) = 0 := by
    refine lagrangeProj_aeval_zero_of_roots A s f hinj hann _ fun j hj => ?_
    simp only [eval_sub, eval_mul]
    by_cases hji : j = i
    · subst hji; rw [Lagrange.eval_basis_self hinj hi]; ring
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hji) hj]; ring
  rw [map_sub, map_mul] at h0
  exact sub_eq_zero.mp h0

theorem lagrangeProj_mul_ne (A : Matrix ι ι ℝ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn f s) (hann : aeval A (∏ j ∈ s, (X - C (f j))) = 0)
    {i j : ℕ} (hi : i ∈ s) (_hj : j ∈ s) (hne : i ≠ j) :
    lagrangeProj A s f i * lagrangeProj A s f j = 0 := by
  have h0 : aeval A (Lagrange.basis s f i * Lagrange.basis s f j) = 0 := by
    refine lagrangeProj_aeval_zero_of_roots A s f hinj hann _ fun l hl => ?_
    rw [eval_mul]
    by_cases hli : l = i
    · subst hli; rw [Lagrange.eval_basis_of_ne hne.symm hl, mul_zero]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hli) hl, zero_mul]
  rw [map_mul] at h0
  exact h0

theorem lagrangeProj_sum (A : Matrix ι ι ℝ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn f s) (hann : aeval A (∏ j ∈ s, (X - C (f j))) = 0) :
    ∑ i ∈ s, lagrangeProj A s f i = 1 := by
  have h0 : aeval A ((∑ i ∈ s, Lagrange.basis s f i) - 1) = 0 := by
    refine lagrangeProj_aeval_zero_of_roots A s f hinj hann _ fun j hj => ?_
    rw [eval_sub, eval_finsetSum, eval_one, Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hinj hj, sub_self]
    · intro i _ hij; exact Lagrange.eval_basis_of_ne hij hj
    · intro h; exact absurd hj h
  rw [map_sub, map_sum, map_one] at h0
  exact sub_eq_zero.mp h0

theorem lagrangeProj_mul_A (A : Matrix ι ι ℝ) (s : Finset ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn f s) (hann : aeval A (∏ j ∈ s, (X - C (f j))) = 0)
    {i : ℕ} (hi : i ∈ s) :
    A * lagrangeProj A s f i = f i • lagrangeProj A s f i := by
  have h0 : aeval A ((X - C (f i)) * Lagrange.basis s f i) = 0 := by
    refine lagrangeProj_aeval_zero_of_roots A s f hinj hann _ fun j hj => ?_
    rw [eval_mul, eval_sub, eval_X, eval_C]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hji) hj, mul_zero]
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul] at h0
  exact sub_eq_zero.mp h0

theorem aeval_interpolate_eq_sum (A : Matrix ι ι ℝ) (s : Finset ℕ) (f w : ℕ → ℝ) :
    aeval A (Lagrange.interpolate s f w) = ∑ i ∈ s, w i • lagrangeProj A s f i := by
  rw [Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rfl

theorem lagrangeProj_vanish_of_sub_annih (A G : Matrix ι ι ℝ) (s t : Finset ℕ) (f : ℕ → ℝ)
    (hinj : Set.InjOn f s) (hts : t ⊆ s)
    (hann_sub : aeval A (∏ j ∈ t, (X - C (f j))) * G = 0)
    {i : ℕ} (_hi : i ∈ s) (hit : i ∉ t) :
    lagrangeProj A s f i * G = 0 := by
  have hdvd : (∏ j ∈ t, (X - C (f j))) ∣ Lagrange.basis s f i := by
    refine prod_X_sub_dvd_of_roots t f (hinj.mono hts) _ fun j hj => ?_
    have hij : i ≠ j := fun h => hit (h ▸ hj)
    exact Lagrange.eval_basis_of_ne hij (hts hj)
  obtain ⟨q, hq⟩ := hdvd
  unfold lagrangeProj
  rw [hq, mul_comm, map_mul, Matrix.mul_assoc, hann_sub, Matrix.mul_zero]

end LagrangeProj

/-! ### Elementary Cauchy–Schwarz row-sum bounds for `upB`, `upBᵀ`, and `rSame` -/

private lemma upB_rowsum (B : Finset α) (r : ℕ) (S : lev α (r + 1)) :
    ∑ T : lev α r, upB α B r S T = ((S.1 ∩ B).card : ℝ) := by
  have e0 : ∑ T : lev α r, upB α B r S T =
      ∑ T : lev α r, if T.1 ⊆ S.1 ∧ S.1 \ T.1 ⊆ B then (1 : ℝ) else 0 := rfl
  rw [e0, sum_lev_boole r (fun T => T ⊆ S.1 ∧ S.1 \ T ⊆ B), card_erase_inside B S]

private lemma upB_colsum (B : Finset α) (r : ℕ) (T : lev α r) :
    ∑ S : lev α (r + 1), upB α B r S T = ((B.card - (T.1 ∩ B).card : ℕ) : ℝ) := by
  have e0 : ∑ S : lev α (r + 1), upB α B r S T =
      ∑ S : lev α (r + 1), if T.1 ⊆ S.1 ∧ S.1 \ T.1 ⊆ B then (1 : ℝ) else 0 := rfl
  rw [e0, sum_lev_boole (r + 1) (fun S => T.1 ⊆ S ∧ S \ T.1 ⊆ B), card_insert_inside B T]

/-- Generic unweighted Schur row/column-sum L2 bound for a nonnegative rectangular matrix. -/
theorem nonneg_mat_mulVec_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hnn : ∀ i j, 0 ≤ A i j)
    (R C : ℝ) (hR : ∀ i, ∑ j, A i j ≤ R) (hC : ∀ j, ∑ i, A i j ≤ C)
    (hR0 : 0 ≤ R) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ R * C * (x ⬝ᵥ x) := by
  have hrow : ∀ i, ((A *ᵥ x) i) ^ 2 ≤ R * ∑ j, A i j * (x j) ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun j => Real.sqrt (A i j)) (fun j => Real.sqrt (A i j) * x j)
    have hlhs : (∑ j, Real.sqrt (A i j) * (Real.sqrt (A i j) * x j)) = (A *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnn i j)]
    have hr1 : (∑ j, (Real.sqrt (A i j)) ^ 2) = ∑ j, A i j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn i j)
    have hr2 : (∑ j, (Real.sqrt (A i j) * x j) ^ 2) = ∑ j, A i j * (x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hnn i j)]
    rw [hlhs, hr1, hr2] at hcs
    have hsum_nn : 0 ≤ ∑ j, A i j * (x j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right (hR i) hsum_nn)
  calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
      = ∑ i, ((A *ᵥ x) i) ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
    _ ≤ ∑ i, R * ∑ j, A i j * (x j) ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = R * ∑ j, (∑ i, A i j) * (x j) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ R * ∑ j, C * (x j) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hR0
        exact mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)
    _ = R * C * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, ← mul_assoc]
        congr 1
        exact Finset.sum_congr rfl fun j _ => sq _

omit [Fintype α] in
private lemma upB_nonneg (B : Finset α) (r : ℕ) (S : lev α (r + 1)) (T : lev α r) :
    0 ≤ upB α B r S T := by
  unfold upB; split_ifs <;> norm_num

/-- Exact row-sum bound for `upBᵀ` on grade `t + 1`:
`‖upBᵀ x‖₂² ≤ (t + 1)(|B| - t) ‖x‖₂²` whenever `gradeG (r + 1) (t + 1) *ᵥ x = x`. -/
theorem upBT_mulVec_sq_le (B : Finset α) (r t : ℕ) (x : lev α (r + 1) → ℝ)
    (hx : gradeG α B (r + 1) (t + 1) *ᵥ x = x) :
    ((upB α B r)ᵀ *ᵥ x) ⬝ᵥ ((upB α B r)ᵀ *ᵥ x) ≤
      ((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ) * (x ⬝ᵥ x) := by
  -- Restrict to the matrix A = (upB r)ᵀ * gradeG (r+1) (t+1), which has identical action on x!
  let A : Matrix (lev α r) (lev α (r + 1)) ℝ := (upB α B r)ᵀ * gradeG α B (r + 1) (t + 1)
  have hAx : A *ᵥ x = (upB α B r)ᵀ *ᵥ x := by
    show ((upB α B r)ᵀ * gradeG α B (r + 1) (t + 1)) *ᵥ x = _
    rw [← Matrix.mulVec_mulVec, hx]
  rw [← hAx]
  have hnn : ∀ T S, 0 ≤ A T S := by
    intro T S
    simp only [A, gradeG, Matrix.mul_diagonal, Matrix.transpose_apply]
    split_ifs
    · rw [mul_one]; exact upB_nonneg B r S T
    · rw [mul_zero]
  have hR : ∀ T, ∑ S, A T S ≤ ((B.card - t : ℕ) : ℝ) := by
    intro T
    have hA' : A = gradeG α B r t * (upB α B r)ᵀ := upBT_gradeG_succ B r t
    rw [hA']
    simp only [gradeG, Matrix.diagonal_mul, Matrix.transpose_apply]
    by_cases ht : (T.1 ∩ B).card = t
    · simp only [ht, ↓reduceIte, one_mul, upB_colsum]
      exact le_rfl
    · simp only [ht, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
  have hC : ∀ S, ∑ T, A T S ≤ ((t + 1 : ℕ) : ℝ) := by
    intro S
    simp only [A, gradeG, Matrix.mul_diagonal, Matrix.transpose_apply]
    by_cases ht : (S.1 ∩ B).card = t + 1
    · simp only [ht, ↓reduceIte, mul_one, upB_rowsum]
      exact le_rfl
    · simp only [ht, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
  have h := nonneg_mat_mulVec_sq_le A hnn ((B.card - t : ℕ) : ℝ) ((t + 1 : ℕ) : ℝ) hR hC
    (Nat.cast_nonneg _) x
  linarith

/-- Exact row-sum bound for `upB` on grade `t`:
`‖upB y‖₂² ≤ (t + 1)(|B| - t) ‖y‖₂²` whenever `gradeG r t *ᵥ y = y`. -/
theorem upB_mulVec_sq_le (B : Finset α) (r t : ℕ) (y : lev α r → ℝ)
    (hy : gradeG α B r t *ᵥ y = y) :
    (upB α B r *ᵥ y) ⬝ᵥ (upB α B r *ᵥ y) ≤
      ((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ) * (y ⬝ᵥ y) := by
  let A : Matrix (lev α (r + 1)) (lev α r) ℝ := upB α B r * gradeG α B r t
  have hAy : A *ᵥ y = upB α B r *ᵥ y := by
    show (upB α B r * gradeG α B r t) *ᵥ y = _
    rw [← Matrix.mulVec_mulVec, hy]
  rw [← hAy]
  have hnn : ∀ S T, 0 ≤ A S T := by
    intro S T
    simp only [A, gradeG, Matrix.mul_diagonal]
    split_ifs
    · rw [mul_one]; exact upB_nonneg B r S T
    · rw [mul_zero]
  have hR : ∀ S, ∑ T, A S T ≤ ((t + 1 : ℕ) : ℝ) := by
    intro S
    have hA' : A = gradeG α B (r + 1) (t + 1) * upB α B r := upB_gradeG B r t
    rw [hA']
    simp only [gradeG, Matrix.diagonal_mul]
    by_cases ht : (S.1 ∩ B).card = t + 1
    · simp only [ht, ↓reduceIte, one_mul, upB_rowsum]
      exact le_rfl
    · simp only [ht, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
  have hC : ∀ T, ∑ S, A S T ≤ ((B.card - t : ℕ) : ℝ) := by
    intro T
    simp only [A, gradeG, Matrix.mul_diagonal]
    by_cases ht : (T.1 ∩ B).card = t
    · simp only [ht, ↓reduceIte, mul_one, upB_colsum]
      exact le_rfl
    · simp only [ht, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
  exact nonneg_mat_mulVec_sq_le A hnn ((t + 1 : ℕ) : ℝ) ((B.card - t : ℕ) : ℝ) hR hC
    (Nat.cast_nonneg _) y

/-- Elementary L2 bound for `upB * upBᵀ` on grade `t`:
`‖(upB * upBᵀ) x‖₂² ≤ (t * (|B| - t + 1))² ‖x‖₂²` (bounded independently of `N`!). -/
theorem upB_upBT_mulVec_sq_le (B : Finset α) (r t : ℕ) (x : lev α (r + 1) → ℝ)
    (hx : gradeG α B (r + 1) t *ᵥ x = x) :
    ((upB α B r * (upB α B r)ᵀ) *ᵥ x) ⬝ᵥ ((upB α B r * (upB α B r)ᵀ) *ᵥ x) ≤
      (((t : ℝ) * ((B.card : ℝ) + 1)) ^ 2) * (x ⬝ᵥ x) := by
  cases t with
  | zero =>
    have hz : (upB α B r * (upB α B r)ᵀ) *ᵥ x = 0 := by
      rw [← hx, Matrix.mulVec_mulVec, Matrix.mul_assoc, upBT_gradeG_zero, Matrix.mul_zero,
        Matrix.zero_mulVec]
    rw [hz]; simp
  | succ t =>
    have hy : gradeG α B r t *ᵥ ((upB α B r)ᵀ *ᵥ x) = (upB α B r)ᵀ *ᵥ x := by
      rw [Matrix.mulVec_mulVec, ← upBT_gradeG_succ B r t, ← Matrix.mulVec_mulVec, hx]
    rw [← Matrix.mulVec_mulVec]
    have h1 := upB_mulVec_sq_le B r t ((upB α B r)ᵀ *ᵥ x) hy
    have h2 := upBT_mulVec_sq_le B r t x hx
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hle : ((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * ((B.card : ℝ) + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : ((B.card - t : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Nat.sub_le B.card t
      linarith
    have hprod_nn : 0 ≤ ((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ) := by positivity
    calc (upB α B r *ᵥ ((upB α B r)ᵀ *ᵥ x)) ⬝ᵥ (upB α B r *ᵥ ((upB α B r)ᵀ *ᵥ x))
        ≤ (((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ)) *
            ((((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ)) * (x ⬝ᵥ x)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hprod_nn)
      _ = (((t + 1 : ℕ) : ℝ) * ((B.card - t : ℕ) : ℝ)) ^ 2 * (x ⬝ᵥ x) := by ring
      _ ≤ (((t + 1 : ℕ) : ℝ) * ((B.card : ℝ) + 1)) ^ 2 * (x ⬝ᵥ x) := by
          refine mul_le_mul_of_nonneg_right ?_ hxx
          exact pow_le_pow_left₀ hprod_nn hle 2

/-- Exact `upR * upRᵀ` eigenvalue action on `gradeG (r + 1) t ∩ Pi b`:
`(upR r * (upR r)ᵀ) *ᵥ x = ((u - b)(M + 1 - u - b)) • x`, where `u = r + 1 - t`, `M = |α| - |B|`. -/
theorem upR_upRT_mulVec_of_grade_lap (B : Finset α) (r t b : ℕ) (ht : t ≤ r + 1)
    (x : lev α (r + 1) → ℝ)
    (hxG : gradeG α B (r + 1) t *ᵥ x = x)
    (hxL : LapR α B (r + 1) *ᵥ x = betaR (Fintype.card α - B.card) b • x) :
    (upR α B r * (upR α B r)ᵀ) *ᵥ x =
      ((((r + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
        (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((r + 1 - t : ℕ) : ℝ) - (b : ℝ))) • x := by
  have hdiag :
      Matrix.diagonal (fun S : lev α (r + 1) =>
        (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) *ᵥ x =
      (((r + 1 - t : ℕ) : ℝ) *
        (((Fintype.card α - B.card : ℕ) : ℝ) - ((r + 1 - t : ℕ) : ℝ) + 1)) • x := by
    rw [← hxG, Matrix.mulVec_mulVec]
    funext S
    simp only [gradeG, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul]
    by_cases hS : (S.1 ∩ B).card = t
    · have hu : uCard B S = r + 1 - t := by have := uCard_add_inter_card B S; omega
      simp only [hS, ↓reduceIte, mul_one, hu]
      have hxS : x S = (gradeG α B (r + 1) t *ᵥ x) S := (congrFun hxG S).symm
      rw [hxS]
      simp [gradeG, Matrix.mulVec_diagonal, hS]
    · have hxS : x S = 0 := by
        have h0 := congrFun hxG S
        simp only [gradeG, Matrix.mulVec_diagonal, hS, ↓reduceIte, zero_mul] at h0
        exact h0.symm
      simp [hS, hxS]
  have hsub : (upR α B r * (upR α B r)ᵀ) *ᵥ x =
      Matrix.diagonal (fun S : lev α (r + 1) =>
        (uCard B S : ℝ) * (((Fintype.card α - B.card : ℕ) : ℝ) - (uCard B S : ℝ) + 1)) *ᵥ x -
      LapR α B (r + 1) *ᵥ x := by
    show _ = _ - (Matrix.diagonal _ - upR α B r * (upR α B r)ᵀ) *ᵥ x
    rw [Matrix.sub_mulVec]; abel
  rw [hsub, hdiag, hxL, ← sub_smul]
  congr 1
  unfold betaR; ring

/-- Exact squared norm of `(upR r)ᵀ *ᵥ x` on `gradeG (r + 1) t ∩ Pi b`. -/
theorem upRT_mulVec_sq_eq (B : Finset α) (r t b : ℕ) (ht : t ≤ r + 1)
    (x : lev α (r + 1) → ℝ)
    (hxG : gradeG α B (r + 1) t *ᵥ x = x)
    (hxL : LapR α B (r + 1) *ᵥ x = betaR (Fintype.card α - B.card) b • x) :
    ((upR α B r)ᵀ *ᵥ x) ⬝ᵥ ((upR α B r)ᵀ *ᵥ x) =
      ((((r + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
        (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((r + 1 - t : ℕ) : ℝ) - (b : ℝ))) *
      (x ⬝ᵥ x) := by
  calc ((upR α B r)ᵀ *ᵥ x) ⬝ᵥ ((upR α B r)ᵀ *ᵥ x)
      = x ⬝ᵥ (upR α B r *ᵥ ((upR α B r)ᵀ *ᵥ x)) := by
          symm; rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = x ⬝ᵥ ((upR α B r * (upR α B r)ᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (((((r + 1 - t : ℕ) : ℝ) - (b : ℝ)) *
          (((Fintype.card α - B.card : ℕ) : ℝ) + 1 - ((r + 1 - t : ℕ) : ℝ) - (b : ℝ))) • x) := by
          rw [upR_upRT_mulVec_of_grade_lap B r t b ht x hxG hxL]
    _ = _ := by rw [dotProduct_smul, smul_eq_mul]

end Commutators

end SplitOps

end GroverParallel
