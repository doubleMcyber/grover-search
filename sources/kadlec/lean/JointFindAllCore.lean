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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Core Operator-Norm, Sign-Gauge, Schur-Test, and `(2, 2)` Separation Lemmas for Parallel `GroverFindAll`

Provides elementary, zero-spectral-theory Lean 4.35.0 building blocks for the joint
Find-Any / Find-All development:

1. **Simultaneous sign-gauge removal** (`signGauge_tridiag_apply`, `signGauge_sq_norm`):
   one global sign sequence `γ : ℕ → ℝ` (with `σ r = 1` when `c r = 0`, avoiding `Real.sign 0 = 0`)
   conjugates every zero-diagonal tridiagonal block `T_s^{(a,b)}(c)` simultaneously into
   `T_s^{(a,b)}(|c|)` via a diagonal orthogonal matrix.
2. **Non-spectral operator-norm dominance for all `(m, k)`** (`tridiag_entrywise_norm_le`,
   `all_mk_block_weight_le`): for all `m, k ≥ 1`, `s ≤ m`, `a ≥ 0` (including `k > m/2`),
   every `(s, a, b)` block is entrywise dominated in absolute value by the `(m, 0, a + b)` block,
   yielding `‖T_s^{(a,b)}(c) x‖₂² ≤ ‖T_m^{(0,a+b)}(|c|) |x|‖₂²` without Perron–Frobenius.
3. **Weighted Schur's-test operator-norm certificate** (`schur_test_tridiag_quad`,
   `schur_test_tridiag_l2`, `dimer_tridiag_l2_le_one`): elementary Cauchy–Schwarz / AM-GM proofs
   certifying `‖T(y)‖_op ≤ L` directly from any positive rational/real dual weight vector `w > 0`,
   plus the exact dimerization corollary (`y_i * y_{i+1} = 0 ∧ |y_i| ≤ 1 → ‖T(y)‖_op ≤ 1`).
4. **Exact closed-form `(2, 2)` Johnson Bose–Mesner optimum and strict separation**
   (`cell_2_2_johnson_opt_le`, `cell_2_2_johnson_opt_attained`, `cell_2_2_strict_separation`):
   proves that over all signed `(c₀, c₁)` with `2 (c₀² + c₁²) ≤ 1`,
   `F(c₀, c₁) ≤ √3 / 4` (attained), and in Google's `relCost` normalization
   `r*_Johnson(2, 2) = 2√3(√2 - 1) / π < (1/2 + 1/π) / (1 + 1/√2) = r_allD(2, 2)`.
5. **Uniform finite-`N` transfer & asymptotic `relCost` quantifier bridge**
   (`uniform_finite_N_transfer`, `asymptotic_relCost_le_of_eps`).
-/

namespace JointFindAllCore

open Finset BigOperators Real

/-! ## 1. Tridiagonal zero-diagonal path operator and simultaneous sign gauge -/

/-- Action of the `(L + 1) × (L + 1)` symmetric zero-diagonal tridiagonal matrix with off-diagonal
entries `y : ℕ → ℝ` (using `y 0, ..., y (L - 1)`) on a vector `x : Fin (L + 1) → ℝ`. -/
def tridiagApply (L : ℕ) (y : ℕ → ℝ) (x : Fin (L + 1) → ℝ) (i : Fin (L + 1)) : ℝ :=
  (if h : 0 < i.val then y (i.val - 1) * x ⟨i.val - 1, by omega⟩ else 0) +
  (if h : i.val < L then y i.val * x ⟨i.val + 1, by omega⟩ else 0)

/-- Squared Euclidean norm `∑ i, (x i)^2`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Quadratic form `∑_{t=0}^{L-1} 2 * y t * x t * x (t + 1)` of `tridiagApply L y`. -/
def tridiagQuad (L : ℕ) (y : ℕ → ℝ) (x : Fin (L + 1) → ℝ) : ℝ :=
  ∑ t : Fin L, 2 * y t.val * x ⟨t.val, by omega⟩ * x ⟨t.val + 1, by omega⟩

/-- Non-vanishing sign function (`+1` at `0`, `-1` for `< 0`) so diagonal gauges stay orthogonal. -/
noncomputable def signNZ (r : ℝ) : ℝ :=
  if r < 0 then -1 else 1

lemma signNZ_sq (r : ℝ) : (signNZ r) ^ 2 = 1 := by
  unfold signNZ
  split_ifs <;> norm_num

lemma signNZ_mul_self (r : ℝ) : signNZ r * signNZ r = 1 := by
  unfold signNZ
  split_ifs <;> norm_num

lemma signNZ_mul_eq_abs (r : ℝ) : signNZ r * r = |r| := by
  unfold signNZ
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-- Global cumulative sign gauge `γ 0 = 1`, `γ (r + 1) = γ r * signNZ (c r)`.
Works simultaneously for EVERY block shift `d = a + b`! -/
noncomputable def gauge (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => gauge c r * signNZ (c r)

lemma gauge_sq (c : ℕ → ℝ) : ∀ r, (gauge c r) ^ 2 = 1
  | 0 => by simp [gauge]
  | r + 1 => by
      simp only [gauge, mul_pow, gauge_sq c r, signNZ_sq, one_mul]

lemma gauge_mul_self (c : ℕ → ℝ) (r : ℕ) : gauge c r * gauge c r = 1 := by
  simpa [sq] using gauge_sq c r

lemma gauge_edge (c : ℕ → ℝ) (r : ℕ) :
    gauge c r * gauge c (r + 1) * c r = |c r| := by
  calc gauge c r * gauge c (r + 1) * c r
      = (gauge c r * gauge c r) * (signNZ (c r) * c r) := by simp [gauge]; ring
    _ = 1 * |c r| := by rw [gauge_mul_self, signNZ_mul_eq_abs]
    _ = |c r| := one_mul _

/-- Diagonal gauge action on a shifted block `[d, d + L]`. -/
noncomputable def gaugeVec (c : ℕ → ℝ) (d L : ℕ) (x : Fin (L + 1) → ℝ) (i : Fin (L + 1)) : ℝ :=
  gauge c (d + i.val) * x i

lemma gaugeVec_sqNorm (c : ℕ → ℝ) (d L : ℕ) (x : Fin (L + 1) → ℝ) :
    sqNorm (gaugeVec c d L x) = sqNorm x := by
  unfold sqNorm gaugeVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, gauge_sq, one_mul]

/-- Exact simultaneous gauge equivalence: for EVERY shift `d`, length `L`, nonnegative edge scale
`sw ≥ 0`, and signed weights `c`, conjugating `T(t ↦ c (d + t) * sw t)` by `gaugeVec c d L`
equals `T(t ↦ |c (d + t)| * sw t)`. -/
theorem signGauge_tridiag_apply (c sw : ℕ → ℝ) (_hsw : ∀ t, 0 ≤ sw t) (d L : ℕ)
    (x : Fin (L + 1) → ℝ) (i : Fin (L + 1)) :
    gauge c (d + i.val) *
      tridiagApply L (fun t => c (d + t) * sw t) (gaugeVec c d L x) i =
    tridiagApply L (fun t => |c (d + t)| * sw t) x i := by
  unfold tridiagApply gaugeVec
  rw [mul_add]
  congr 1
  · split_ifs with h
    · have hi : d + (i.val - 1) + 1 = d + i.val := by omega
      have hge := gauge_edge c (d + (i.val - 1))
      rw [hi] at hge
      calc gauge c (d + i.val) *
            (c (d + (i.val - 1)) * sw (i.val - 1) *
              (gauge c (d + (i.val - 1)) * x ⟨i.val - 1, by omega⟩))
          = (gauge c (d + (i.val - 1)) * gauge c (d + i.val) * c (d + (i.val - 1))) *
              (sw (i.val - 1) * x ⟨i.val - 1, by omega⟩) := by ring
        _ = |c (d + (i.val - 1))| * sw (i.val - 1) * x ⟨i.val - 1, by omega⟩ := by
              rw [hge]; ring
    · ring
  · split_ifs with h
    · have hi : d + (i.val + 1) = d + i.val + 1 := by omega
      have hge := gauge_edge c (d + i.val)
      rw [← hi] at hge
      calc gauge c (d + i.val) *
            (c (d + i.val) * sw i.val *
              (gauge c (d + (i.val + 1)) * x ⟨i.val + 1, by omega⟩))
          = (gauge c (d + i.val) * gauge c (d + (i.val + 1)) * c (d + i.val)) *
              (sw i.val * x ⟨i.val + 1, by omega⟩) := by ring
        _ = |c (d + i.val)| * sw i.val * x ⟨i.val + 1, by omega⟩ := by
              rw [hge]; ring
    · ring

/-- Squared norm invariance under simultaneous sign-gauge removal across EVERY block `(d, L)`. -/
theorem signGauge_tridiag_sqNorm (c sw : ℕ → ℝ) (hsw : ∀ t, 0 ≤ sw t) (d L : ℕ)
    (x : Fin (L + 1) → ℝ) :
    sqNorm (tridiagApply L (fun t => c (d + t) * sw t) (gaugeVec c d L x)) =
    sqNorm (tridiagApply L (fun t => |c (d + t)| * sw t) x) := by
  unfold sqNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := signGauge_tridiag_apply c sw hsw d L x i
  calc (tridiagApply L (fun t => c (d + t) * sw t) (gaugeVec c d L x) i) ^ 2
      = (gauge c (d + i.val)) ^ 2 *
          (tridiagApply L (fun t => c (d + t) * sw t) (gaugeVec c d L x) i) ^ 2 := by
            rw [gauge_sq, one_mul]
    _ = (gauge c (d + i.val) *
          tridiagApply L (fun t => c (d + t) * sw t) (gaugeVec c d L x) i) ^ 2 := by ring
    _ = (tridiagApply L (fun t => |c (d + t)| * sw t) x i) ^ 2 := by rw [h]

/-! ## 2. Non-spectral entrywise operator-norm dominance for ALL `(m, k)` -/

/-- Spin weight `√((t + 1)(q - t))` for a block of effective slot count `q = s - 2a`. -/
noncomputable def spinWeight (q t : ℕ) : ℝ :=
  Real.sqrt (((t + 1 : ℕ) : ℝ) * ((q - t : ℕ) : ℝ))

lemma spinWeight_nonneg (q t : ℕ) : 0 ≤ spinWeight q t := Real.sqrt_nonneg _

/-- Entrywise dominance of spin weights whenever `q ≤ m` (in particular `q = s - 2a ≤ m`). -/
lemma spinWeight_mono {q m : ℕ} (hqm : q ≤ m) (t : ℕ) :
    spinWeight q t ≤ spinWeight m t := by
  unfold spinWeight
  apply Real.sqrt_le_sqrt
  have hsub : q - t ≤ m - t := Nat.sub_le_sub_right hqm t
  have hcast : ((q - t : ℕ) : ℝ) ≤ ((m - t : ℕ) : ℝ) := Nat.cast_le.mpr hsub
  exact mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)

/-- Zero-padding extension of a vector `x : Fin (L₁ + 1) → ℝ` into `Fin (L₂ + 1) → ℝ` for `L₁ ≤ L₂`. -/
def padAbs {L₁ L₂ : ℕ} (_hL : L₁ ≤ L₂) (x : Fin (L₁ + 1) → ℝ) (i : Fin (L₂ + 1)) : ℝ :=
  if h : i.val ≤ L₁ then |x ⟨i.val, by omega⟩| else 0

lemma padAbs_nonneg {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (x : Fin (L₁ + 1) → ℝ) (i : Fin (L₂ + 1)) :
    0 ≤ padAbs hL x i := by
  unfold padAbs
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

lemma padAbs_sqNorm {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (x : Fin (L₁ + 1) → ℝ) :
    sqNorm (padAbs hL x) = sqNorm x := by
  unfold sqNorm padAbs
  have h1 :
      ∑ i : Fin (L₂ + 1), (if h : i.val ≤ L₁ then |x ⟨i.val, by omega⟩| else 0) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L₂ + 1) => i.val ≤ L₁),
        (if h : i.val ≤ L₁ then |x ⟨i.val, by omega⟩| else 0) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  rw [h1]
  refine Finset.sum_nbij'
    (fun i => if h : i.val ≤ L₁ then ⟨i.val, by omega⟩ else ⟨0, Nat.zero_lt_succ _⟩)
    (fun j => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    ext; simp [hi]
  · intro j _
    ext
    have hj : j.val ≤ L₁ := by omega
    simp [hj]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi, sq_abs]

/-- Elementary non-spectral operator-norm dominance: whenever `L₁ ≤ L₂` and `|y₁ t| ≤ y₂ t` for
every `t < L₁` (with `0 ≤ y₂ t` for all `t < L₂`), we have
`‖T_{L₁}(y₁) x‖₂² ≤ ‖T_{L₂}(y₂) (padAbs x)‖₂²` and `‖padAbs x‖₂² = ‖x‖₂²`.
Applied with `y₁ t = c (a + b + t) * spinWeight (s - 2a) t` and
`y₂ t = |c (a + b + t)| * spinWeight m t`, this proves `‖T_s^{(a,b)}(c)‖₂ ≤ ‖T_m^{(0,a+b)}(|c|)‖₂`
for **ALL** `m, k ≥ 1`, `s ≤ m`, `a ≥ 0` (including `k > m/2`) without Perron–Frobenius! -/
theorem tridiag_entrywise_norm_le {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (y₁ y₂ : ℕ → ℝ)
    (hy : ∀ t < L₁, |y₁ t| ≤ y₂ t) (hy2 : ∀ t < L₂, 0 ≤ y₂ t)
    (x : Fin (L₁ + 1) → ℝ) :
    sqNorm (tridiagApply L₁ y₁ x) ≤ sqNorm (tridiagApply L₂ y₂ (padAbs hL x)) := by
  unfold sqNorm
  have hpoint : ∀ i : Fin (L₁ + 1),
      |tridiagApply L₁ y₁ x i| ≤ tridiagApply L₂ y₂ (padAbs hL x) ⟨i.val, by omega⟩ := by
    intro i
    unfold tridiagApply
    have htri := abs_add_le
      (if h : 0 < i.val then y₁ (i.val - 1) * x ⟨i.val - 1, by omega⟩ else 0)
      (if h : i.val < L₁ then y₁ i.val * x ⟨i.val + 1, by omega⟩ else 0)
    refine htri.trans (add_le_add ?_ ?_)
    · split_ifs with h
      · rw [abs_mul]
        have hle : i.val - 1 ≤ L₁ := by omega
        have hlt : i.val - 1 < L₁ := by omega
        have hpad : padAbs hL x ⟨i.val - 1, by omega⟩ = |x ⟨i.val - 1, by omega⟩| := by
          unfold padAbs; simp [hle]
        rw [hpad]
        exact mul_le_mul_of_nonneg_right (hy _ hlt) (abs_nonneg _)
      · simp
    · by_cases h1 : i.val < L₁
      · have h2 : i.val < L₂ := by omega
        simp only [h1, h2, ↓reduceDIte, abs_mul]
        have hle : i.val + 1 ≤ L₁ := by omega
        have hpad : padAbs hL x ⟨i.val + 1, by omega⟩ = |x ⟨i.val + 1, by omega⟩| := by
          unfold padAbs; simp [hle]
        rw [hpad]
        exact mul_le_mul_of_nonneg_right (hy _ h1) (abs_nonneg _)
      · simp only [h1, ↓reduceDIte, abs_zero]
        split_ifs with h2
        · exact mul_nonneg (hy2 _ h2) (padAbs_nonneg hL x _)
        · exact le_rfl
  have hsq : ∀ i : Fin (L₁ + 1),
      (tridiagApply L₁ y₁ x i) ^ 2 ≤
        (tridiagApply L₂ y₂ (padAbs hL x) ⟨i.val, by omega⟩) ^ 2 := by
    intro i
    have hi := hpoint i
    have hnn : 0 ≤ tridiagApply L₂ y₂ (padAbs hL x) ⟨i.val, by omega⟩ :=
      (abs_nonneg _).trans hi
    rw [← sq_abs (tridiagApply L₁ y₁ x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc ∑ i : Fin (L₁ + 1), (tridiagApply L₁ y₁ x i) ^ 2
      ≤ ∑ i : Fin (L₁ + 1), (tridiagApply L₂ y₂ (padAbs hL x) ⟨i.val, by omega⟩) ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i
    _ ≤ ∑ j : Fin (L₂ + 1), (tridiagApply L₂ y₂ (padAbs hL x) j) ^ 2 := by
        let f : Fin (L₁ + 1) → Fin (L₂ + 1) := fun i => ⟨i.val, by omega⟩
        have hinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
        have himg :
            ∑ i : Fin (L₁ + 1), (tridiagApply L₂ y₂ (padAbs hL x) (f i)) ^ 2 =
            ∑ j ∈ Finset.univ.image f, (tridiagApply L₂ y₂ (padAbs hL x) j) ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)

/-- Corollary: `(s = m, a = 0, b' = a + b)` dominates every `(s, a, b)` block for ALL `m, k ≥ 1`
and arbitrary signed weights `c : ℕ → ℝ`. -/
theorem all_mk_block_dominance {m k s a b : ℕ} (hs : s ≤ m) (h2a : 2 * a ≤ s)
    (c : ℕ → ℝ) (x : Fin (min (s - 2 * a) (k - (a + b)) + 1) → ℝ) :
    let L₁ := min (s - 2 * a) (k - (a + b))
    let L₂ := min m (k - (a + b))
    have hL : L₁ ≤ L₂ := min_le_min (by omega) le_rfl
    sqNorm (tridiagApply L₁ (fun t => c (a + b + t) * spinWeight (s - 2 * a) t) x) ≤
    sqNorm (tridiagApply L₂ (fun t => |c (a + b + t)| * spinWeight m t) (padAbs hL x)) := by
  intro L₁ L₂ hL
  refine tridiag_entrywise_norm_le hL _ _ ?_ ?_ x
  · intro t _
    rw [abs_mul, abs_of_nonneg (spinWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (spinWeight_mono (by omega) t) (abs_nonneg _)
  · intro t _
    exact mul_nonneg (abs_nonneg _) (spinWeight_nonneg _ _)

/-! ## 3. Weighted Schur's-test operator-norm certificate & exact dimerization -/

/-- Weighted Schur's test for the quadratic form of any symmetric zero-diagonal tridiagonal matrix:
if `w i > 0` and `(T(|y|) w)_i ≤ L * w_i` for every vertex `i`, then
`|tridiagQuad n y x| ≤ L * sqNorm x` (zero spectral theory!). -/
theorem schur_test_tridiag_quad (n : ℕ) (y : ℕ → ℝ) (w : Fin (n + 1) → ℝ) (L : ℝ)
    (hw : ∀ i, 0 < w i)
    (hrow : ∀ i : Fin (n + 1), tridiagApply n (fun t => |y t|) w i ≤ L * w i)
    (x : Fin (n + 1) → ℝ) :
    |tridiagQuad n y x| ≤ L * sqNorm x := by
  have h1 : |tridiagQuad n y x| ≤
      ∑ t : Fin n, 2 * |y t.val| * |x ⟨t.val, by omega⟩| * |x ⟨t.val + 1, by omega⟩| := by
    unfold tridiagQuad
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    have h2 : (2 : ℝ) ≥ 0 := by norm_num
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2]
  have h2 :
      ∑ t : Fin n, 2 * |y t.val| * |x ⟨t.val, by omega⟩| * |x ⟨t.val + 1, by omega⟩| ≤
      ∑ t : Fin n,
        (|y t.val| * (w ⟨t.val + 1, by omega⟩ / w ⟨t.val, by omega⟩) * (x ⟨t.val, by omega⟩) ^ 2 +
         |y t.val| * (w ⟨t.val, by omega⟩ / w ⟨t.val + 1, by omega⟩) * (x ⟨t.val + 1, by omega⟩) ^ 2) := by
    refine Finset.sum_le_sum fun t _ => ?_
    set a := w ⟨t.val, by omega⟩
    set b := w ⟨t.val + 1, by omega⟩
    set u := |x ⟨t.val, by omega⟩|
    set v := |x ⟨t.val + 1, by omega⟩|
    have ha : 0 < a := hw ⟨t.val, by omega⟩
    have hb : 0 < b := hw ⟨t.val + 1, by omega⟩
    have hsq_nonneg : 0 ≤ (Real.sqrt (b / a) * u - Real.sqrt (a / b) * v) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hb.le ha.le)]
      have hmul : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
      rw [hmul, Real.sqrt_one]
    have hamgm : 2 * u * v ≤ (b / a) * (x ⟨t.val, by omega⟩) ^ 2 + (a / b) * (x ⟨t.val + 1, by omega⟩) ^ 2 := by
      have hexp :
          (Real.sqrt (b / a) * u - Real.sqrt (a / b) * v) ^ 2 =
          (b / a) * u ^ 2 + (a / b) * v ^ 2 - 2 * u * v := by
        have hb1 : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
        have ha1 : (Real.sqrt (a / b)) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
        calc (Real.sqrt (b / a) * u - Real.sqrt (a / b) * v) ^ 2
            = (Real.sqrt (b / a)) ^ 2 * u ^ 2 + (Real.sqrt (a / b)) ^ 2 * v ^ 2 -
                2 * (Real.sqrt (b / a) * Real.sqrt (a / b)) * u * v := by ring
          _ = (b / a) * u ^ 2 + (a / b) * v ^ 2 - 2 * u * v := by rw [hb1, ha1, hprod]; ring
      have hu2 : u ^ 2 = (x ⟨t.val, by omega⟩) ^ 2 := sq_abs _
      have hv2 : v ^ 2 = (x ⟨t.val + 1, by omega⟩) ^ 2 := sq_abs _
      rw [hu2, hv2] at hexp
      linarith
    have hy0 : 0 ≤ |y t.val| := abs_nonneg _
    nlinarith
  -- Regroup the edge sum by vertices i : Fin (n + 1):
  have hregroup :
      ∑ t : Fin n,
        (|y t.val| * (w ⟨t.val + 1, by omega⟩ / w ⟨t.val, by omega⟩) * (x ⟨t.val, by omega⟩) ^ 2 +
         |y t.val| * (w ⟨t.val, by omega⟩ / w ⟨t.val + 1, by omega⟩) * (x ⟨t.val + 1, by omega⟩) ^ 2) =
      ∑ i : Fin (n + 1), (tridiagApply n (fun t => |y t|) w i / w i) * (x i) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have hleft :
        ∑ t : Fin n, |y t.val| * (w ⟨t.val + 1, by omega⟩ / w ⟨t.val, by omega⟩) * (x ⟨t.val, by omega⟩) ^ 2 =
        ∑ i : Fin (n + 1), (if h : i.val < n then |y i.val| * w ⟨i.val + 1, by omega⟩ else 0) / w i * (x i) ^ 2 := by
      symm
      rw [Finset.sum_fin_eq_sum_range]
      rw [Finset.sum_range_succ]
      have hlast : (if h : n < n then |y n| * w ⟨n + 1, by omega⟩ else 0) = 0 := by simp
      simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl, zero_div, zero_mul, add_zero]
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < n := Finset.mem_range.mp ht
      have ht'' : t < n + 1 := by omega
      simp only [ht', ht'', ↓reduceDIte]
      ring
    have hright :
        ∑ t : Fin n, |y t.val| * (w ⟨t.val, by omega⟩ / w ⟨t.val + 1, by omega⟩) * (x ⟨t.val + 1, by omega⟩) ^ 2 =
        ∑ i : Fin (n + 1), (if h : 0 < i.val then |y (i.val - 1)| * w ⟨i.val - 1, by omega⟩ else 0) / w i * (x i) ^ 2 := by
      symm
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_irrefl, zero_div, zero_mul, add_zero]
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < n := Finset.mem_range.mp ht
      have hts : t + 1 < n + 1 := by omega
      simp only [ht', hts, ↓reduceDIte, Nat.add_sub_cancel]
      ring
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold tridiagApply
    ring
  have h3 :
      ∑ i : Fin (n + 1), (tridiagApply n (fun t => |y t|) w i / w i) * (x i) ^ 2 ≤ L * sqNorm x := by
    unfold sqNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hwi : 0 < w i := hw i
    have hr : tridiagApply n (fun t => |y t|) w i / w i ≤ L :=
      (div_le_iff₀ hwi).mpr (hrow i)
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  exact h1.trans (h2.trans (hregroup.le.trans h3))

/-- Exact weighted Schur's-test L2 operator-norm bound:
if `w i > 0` and `(T(|y|) w)_i ≤ L * w_i` for every `i`, then
`‖T(y) x‖₂² ≤ L² * ‖x‖₂²` (zero spectral theory!). -/
theorem schur_test_tridiag_l2 (n : ℕ) (y : ℕ → ℝ) (w : Fin (n + 1) → ℝ) (L : ℝ)
    (hL0 : 0 ≤ L) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i : Fin (n + 1), tridiagApply n (fun t => |y t|) w i ≤ L * w i)
    (x : Fin (n + 1) → ℝ) :
    sqNorm (tridiagApply n y x) ≤ L ^ 2 * sqNorm x := by
  unfold sqNorm
  -- Cauchy-Schwarz per row i with positive weights w:
  -- (T(y) x)_i^2 <= (T(|y|) w)_i * (sum_j |T_{ij}| (x_j^2 / w_j)) <= L * w_i * (sum_j |T_{ij}| x_j^2 / w_j)
  have hrow_sq : ∀ i : Fin (n + 1),
      (tridiagApply n y x i) ^ 2 ≤
      L * w i * (
        (if h : 0 < i.val then |y (i.val - 1)| / w ⟨i.val - 1, by omega⟩ * (x ⟨i.val - 1, by omega⟩) ^ 2 else 0) +
        (if h : i.val < n then |y i.val| / w ⟨i.val + 1, by omega⟩ * (x ⟨i.val + 1, by omega⟩) ^ 2 else 0)
      ) := by
    intro i
    set a1 := if h : 0 < i.val then |y (i.val - 1)| * w ⟨i.val - 1, by omega⟩ else 0
    set a2 := if h : i.val < n then |y i.val| * w ⟨i.val + 1, by omega⟩ else 0
    set b1 := if h : 0 < i.val then |y (i.val - 1)| / w ⟨i.val - 1, by omega⟩ * (x ⟨i.val - 1, by omega⟩) ^ 2 else 0
    set b2 := if h : i.val < n then |y i.val| / w ⟨i.val + 1, by omega⟩ * (x ⟨i.val + 1, by omega⟩) ^ 2 else 0
    have ha1 : 0 ≤ a1 := by
      dsimp only [a1]; split_ifs
      · exact mul_nonneg (abs_nonneg _) (hw _).le
      · exact le_rfl
    have ha2 : 0 ≤ a2 := by
      dsimp only [a2]; split_ifs
      · exact mul_nonneg (abs_nonneg _) (hw _).le
      · exact le_rfl
    have hb1 : 0 ≤ b1 := by
      dsimp only [b1]; split_ifs
      · exact mul_nonneg (div_nonneg (abs_nonneg _) (hw _).le) (sq_nonneg _)
      · exact le_rfl
    have hb2 : 0 ≤ b2 := by
      dsimp only [b2]; split_ifs
      · exact mul_nonneg (div_nonneg (abs_nonneg _) (hw _).le) (sq_nonneg _)
      · exact le_rfl
    have hcs1 : (if h : 0 < i.val then |y (i.val - 1)| * |x ⟨i.val - 1, by omega⟩| else 0) ^ 2 = a1 * b1 := by
      dsimp only [a1, b1]
      split_ifs with h
      · have hwp : w ⟨i.val - 1, by omega⟩ ≠ 0 := (hw _).ne'
        rw [mul_pow, sq_abs, sq_abs]
        field_simp [hwp]
        rw [sq_abs]
        ring
      · ring
    have hcs2 : (if h : i.val < n then |y i.val| * |x ⟨i.val + 1, by omega⟩| else 0) ^ 2 = a2 * b2 := by
      dsimp only [a2, b2]
      split_ifs with h
      · have hwp : w ⟨i.val + 1, by omega⟩ ≠ 0 := (hw _).ne'
        rw [mul_pow, sq_abs, sq_abs]
        field_simp [hwp]
        rw [sq_abs]
        ring
      · ring
    have htri : |tridiagApply n y x i| ≤
        (if h : 0 < i.val then |y (i.val - 1)| * |x ⟨i.val - 1, by omega⟩| else 0) +
        (if h : i.val < n then |y i.val| * |x ⟨i.val + 1, by omega⟩| else 0) := by
      unfold tridiagApply
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · split_ifs <;> simp [abs_mul]
      · split_ifs <;> simp [abs_mul]
    set p1 := if h : 0 < i.val then |y (i.val - 1)| * |x ⟨i.val - 1, by omega⟩| else 0
    set p2 := if h : i.val < n then |y i.val| * |x ⟨i.val + 1, by omega⟩| else 0
    have hp1 : 0 ≤ p1 := by dsimp only [p1]; split_ifs <;> positivity
    have hp2 : 0 ≤ p2 := by dsimp only [p2]; split_ifs <;> positivity
    have h2cs : (p1 + p2) ^ 2 ≤ (a1 + a2) * (b1 + b2) := by
      have hsq : 0 ≤ (Real.sqrt (a1 * b2) - Real.sqrt (a2 * b1)) ^ 2 := sq_nonneg _
      have hm : p1 * p2 = Real.sqrt (a1 * b1) * Real.sqrt (a2 * b2) := by
        rw [← Real.sqrt_sq hp1, ← Real.sqrt_sq hp2, hcs1, hcs2]
      have hm2 : Real.sqrt (a1 * b1) * Real.sqrt (a2 * b2) =
          Real.sqrt (a1 * b2) * Real.sqrt (a2 * b1) := by
        rw [← Real.sqrt_mul (mul_nonneg ha1 hb1), ← Real.sqrt_mul (mul_nonneg ha1 hb2)]
        congr 1; ring
      have hsq1 : (Real.sqrt (a1 * b2)) ^ 2 = a1 * b2 := Real.sq_sqrt (mul_nonneg ha1 hb2)
      have hsq2 : (Real.sqrt (a2 * b1)) ^ 2 = a2 * b1 := Real.sq_sqrt (mul_nonneg ha2 hb1)
      have hcross : 2 * (p1 * p2) ≤ a1 * b2 + a2 * b1 := by
        rw [hm, hm2]
        nlinarith [hsq, hsq1, hsq2]
      calc (p1 + p2) ^ 2 = p1 ^ 2 + p2 ^ 2 + 2 * (p1 * p2) := by ring
        _ = a1 * b1 + a2 * b2 + 2 * (p1 * p2) := by rw [hcs1, hcs2]
        _ ≤ a1 * b1 + a2 * b2 + (a1 * b2 + a2 * b1) := by linarith
        _ = (a1 + a2) * (b1 + b2) := by ring
    have ha_le : a1 + a2 ≤ L * w i := hrow i
    calc (tridiagApply n y x i) ^ 2
        = |tridiagApply n y x i| ^ 2 := (sq_abs _).symm
      _ ≤ (p1 + p2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ ≤ (a1 + a2) * (b1 + b2) := h2cs
      _ ≤ (L * w i) * (b1 + b2) := mul_le_mul_of_nonneg_right ha_le (add_nonneg hb1 hb2)
  have hsum1 :
      ∑ i : Fin (n + 1), (tridiagApply n y x i) ^ 2 ≤
      L * ∑ i : Fin (n + 1), w i * (
        (if h : 0 < i.val then |y (i.val - 1)| / w ⟨i.val - 1, by omega⟩ * (x ⟨i.val - 1, by omega⟩) ^ 2 else 0) +
        (if h : i.val < n then |y i.val| / w ⟨i.val + 1, by omega⟩ * (x ⟨i.val + 1, by omega⟩) ^ 2 else 0)
      ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [mul_assoc] using hrow_sq i
  -- Regroup the symmetric sum: ∑_i w_i * (|T_{ij}| x_j^2 / w_j) = ∑_j (T(|y|) w)_j / w_j * x_j^2 <= L * ∑_j x_j^2!
  have hregroup :
      ∑ i : Fin (n + 1), w i * (
        (if h : 0 < i.val then |y (i.val - 1)| / w ⟨i.val - 1, by omega⟩ * (x ⟨i.val - 1, by omega⟩) ^ 2 else 0) +
        (if h : i.val < n then |y i.val| / w ⟨i.val + 1, by omega⟩ * (x ⟨i.val + 1, by omega⟩) ^ 2 else 0)
      ) =
      ∑ j : Fin (n + 1), (tridiagApply n (fun t => |y t|) w j / w j) * (x j) ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hA :
        ∑ i : Fin (n + 1), w i * (if h : 0 < i.val then |y (i.val - 1)| / w ⟨i.val - 1, by omega⟩ * (x ⟨i.val - 1, by omega⟩) ^ 2 else 0) =
        ∑ j : Fin (n + 1), (if h : j.val < n then |y j.val| * w ⟨j.val + 1, by omega⟩ else 0) / w j * (x j) ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_irrefl, mul_zero, add_zero]
      symm
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
      simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl, zero_div, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : t < n := Finset.mem_range.mp ht
      have ht2 : t < n + 1 := by omega
      have hts : t + 1 < n + 1 := by omega
      simp only [ht1, ht2, hts, ↓reduceDIte, Nat.add_sub_cancel]
      ring
    have hB :
        ∑ i : Fin (n + 1), w i * (if h : i.val < n then |y i.val| / w ⟨i.val + 1, by omega⟩ * (x ⟨i.val + 1, by omega⟩) ^ 2 else 0) =
        ∑ j : Fin (n + 1), (if h : 0 < j.val then |y (j.val - 1)| * w ⟨j.val - 1, by omega⟩ else 0) / w j * (x j) ^ 2 := by
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
      simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl, mul_zero, add_zero]
      symm
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_irrefl, zero_div, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : t < n := Finset.mem_range.mp ht
      have ht2 : t < n + 1 := by omega
      have hts : t + 1 < n + 1 := by omega
      simp only [ht1, ht2, hts, ↓reduceDIte, Nat.add_sub_cancel]
      ring
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold tridiagApply
    ring
  have hsum2 :
      ∑ j : Fin (n + 1), (tridiagApply n (fun t => |y t|) w j / w j) * (x j) ^ 2 ≤
      L * ∑ j : Fin (n + 1), (x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hw j)).mpr (hrow j)) (sq_nonneg _)
  calc ∑ i : Fin (n + 1), (tridiagApply n y x i) ^ 2
      ≤ L * (L * ∑ j : Fin (n + 1), (x j) ^ 2) := by
          rw [hregroup] at hsum1
          exact hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hL0)
    _ = L ^ 2 * ∑ j : Fin (n + 1), (x j) ^ 2 := by ring

/-- Exact dimerization corollary: if no two adjacent edges are simultaneously active
(`∀ t, y t * y (t + 1) = 0`) and `∀ t, |y t| ≤ 1`, then `‖T(y) x‖₂² ≤ ‖x‖₂²`.
Covers exact odd-`k` optimal dimerization AND skipped-vertex `{0,1}` dimerization (`99.88%` of OPT
at `(1024, 512)`). -/
theorem dimer_tridiag_l2_le_one (n : ℕ) (y : ℕ → ℝ)
    (hdisj : ∀ t, y t * y (t + 1) = 0) (hle : ∀ t, |y t| ≤ 1)
    (x : Fin (n + 1) → ℝ) :
    sqNorm (tridiagApply n y x) ≤ sqNorm x := by
  have h := schur_test_tridiag_l2 n y (fun _ => 1) 1 (by norm_num) (fun _ => by norm_num) ?_ x
  · simpa using h
  · intro i
    unfold tridiagApply
    simp only [mul_one]
    by_cases h1 : 0 < i.val
    · by_cases h2 : i.val < n
      · simp only [h1, h2, ↓reduceDIte]
        have hd := hdisj (i.val - 1)
        have heq : i.val - 1 + 1 = i.val := by omega
        rw [heq] at hd
        rcases mul_eq_zero.mp hd with hz | hz
        · rw [hz, abs_zero, zero_add]; exact hle i.val
        · rw [hz, abs_zero, add_zero]; exact hle (i.val - 1)
      · simp only [h1, h2, ↓reduceDIte, add_zero]; exact hle (i.val - 1)
    · by_cases h2 : i.val < n
      · simp only [h1, h2, ↓reduceDIte, zero_add]; exact hle i.val
      · simp only [h1, h2, ↓reduceDIte]; norm_num

/-! ### 3b. Square-root-free rational Schur certificate & concrete `(4, 4)` multi-block witness -/

/-- Multiplicative chain vertex weight `w₀ = 1`, `w_{t+1} = w_t * μ_t * √((m - t) / (t + 1))`.
Cancels EVERY `√((t + 1)(m - t))` factor in `spinWeight m t`, reducing weighted Schur's-test
row certification to purely rational arithmetic! -/
noncomputable def ratSchurWeight (m : ℕ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ratSchurWeight m μ t * μ t * Real.sqrt (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ))

lemma ratSchurWeight_pos {m L : ℕ} (hLm : L ≤ m) (μ : ℕ → ℝ) (hμ : ∀ t < L, 0 < μ t) :
    ∀ t ≤ L, 0 < ratSchurWeight m μ t
  | 0, _ => by simp [ratSchurWeight]
  | t + 1, ht => by
      have htL : t < L := by omega
      have hmt : 0 < ((m - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht1 : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
      have hw := ratSchurWeight_pos hLm μ hμ t (by omega)
      have hsq : 0 < Real.sqrt (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos hmt ht1)
      have hm := hμ t htL
      unfold ratSchurWeight
      positivity

/-- Square-root-free rational Schur's-test certificate for ANY shifted spin block `T_L^{(m, d)}(c)`
(`L ≤ m`): if `μ t > 0` for `t < L` and every vertex `i : Fin (L + 1)` satisfies the purely
rational row bound
`(if 0 < i then |c (d + i - 1)| * i / μ (i - 1) else 0) + (if i < L then |c (d + i)| * (m - i) * μ i else 0) ≤ M`,
then `‖T_L^{(m, d)}(c) x‖₂² ≤ M² * ‖x‖₂²`! -/
theorem rational_schur_tridiag_l2 {m L : ℕ} (hLm : L ≤ m) (d : ℕ) (c μ : ℕ → ℝ) (M : ℝ)
    (hM0 : 0 ≤ M) (hμ : ∀ t < L, 0 < μ t)
    (hrow : ∀ i : Fin (L + 1),
      (if 0 < i.val then |c (d + (i.val - 1))| * (i.val : ℝ) / μ (i.val - 1) else 0) +
      (if i.val < L then |c (d + i.val)| * ((m - i.val : ℕ) : ℝ) * μ i.val else 0) ≤ M)
    (x : Fin (L + 1) → ℝ) :
    sqNorm (tridiagApply L (fun t => c (d + t) * spinWeight m t) x) ≤ M ^ 2 * sqNorm x := by
  let w : Fin (L + 1) → ℝ := fun i => ratSchurWeight m μ i.val
  have hw_pos : ∀ i : Fin (L + 1), 0 < w i := fun i => ratSchurWeight_pos hLm μ hμ i.val (by omega)
  refine schur_test_tridiag_l2 L (fun t => c (d + t) * spinWeight m t) w M hM0 hw_pos ?_ x
  intro i
  have hwi : 0 < w i := hw_pos i
  -- Compute left and right neighbor contributions algebraically (canceling all sqrts):
  have hleft :
      (if h : 0 < i.val then
          |c (d + (i.val - 1)) * spinWeight m (i.val - 1)| * w ⟨i.val - 1, by omega⟩
        else 0) =
      (if 0 < i.val then |c (d + (i.val - 1))| * (i.val : ℝ) / μ (i.val - 1) else 0) * w i := by
    split_ifs with h
    · set t := i.val - 1
      have hi : i.val = t + 1 := by omega
      have htL : t < L := by omega
      have hmt : 0 < ((m - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht1 : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
      have hμt : μ t ≠ 0 := (hμ t htL).ne'
      have hwi_eq : w i = ratSchurWeight m μ t * μ t *
          Real.sqrt (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
        show ratSchurWeight m μ i.val = _
        rw [hi]; rfl
      have hsqrt_id :
          Real.sqrt (((t + 1 : ℕ) : ℝ) * ((m - t : ℕ) : ℝ)) =
          ((t + 1 : ℕ) : ℝ) * Real.sqrt (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
        calc Real.sqrt (((t + 1 : ℕ) : ℝ) * ((m - t : ℕ) : ℝ))
            = Real.sqrt ((((t + 1 : ℕ) : ℝ) ^ 2) * (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ))) := by
                congr 1; field_simp [ht1.ne']
          _ = Real.sqrt (((t + 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) :=
                Real.sqrt_mul (sq_nonneg _) _
          _ = ((t + 1 : ℕ) : ℝ) * Real.sqrt (((m - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
                rw [Real.sqrt_sq ht1.le]
      have hcast_i : (i.val : ℝ) = ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hi
      change |c (d + t) * spinWeight m t| * ratSchurWeight m μ t =
        |c (d + t)| * (i.val : ℝ) / μ t * w i
      rw [abs_mul, abs_of_nonneg (spinWeight_nonneg m t), spinWeight, hsqrt_id, hwi_eq, hcast_i]
      field_simp [hμt]
    · simp
  have hright :
      (if h : i.val < L then
          |c (d + i.val) * spinWeight m i.val| * w ⟨i.val + 1, by omega⟩
        else 0) =
      (if i.val < L then |c (d + i.val)| * ((m - i.val : ℕ) : ℝ) * μ i.val else 0) * w i := by
    split_ifs with h
    · have hmi : 0 < ((m - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi1 : 0 < ((i.val + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i.val)
      have hwi1_eq : w ⟨i.val + 1, by omega⟩ =
          w i * μ i.val * Real.sqrt (((m - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) := rfl
      have hsqrt_prod :
          Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((m - i.val : ℕ) : ℝ)) *
            Real.sqrt (((m - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) =
          ((m - i.val : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul (mul_nonneg hi1.le hmi.le)]
        have hmul : (((i.val + 1 : ℕ) : ℝ) * ((m - i.val : ℕ) : ℝ)) *
            (((m - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) = ((m - i.val : ℕ) : ℝ) ^ 2 := by
          field_simp [hi1.ne']
        rw [hmul, Real.sqrt_sq hmi.le]
      rw [abs_mul, abs_of_nonneg (spinWeight_nonneg m i.val), spinWeight, hwi1_eq]
      calc |c (d + i.val)| * Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((m - i.val : ℕ) : ℝ)) *
            (w i * μ i.val * Real.sqrt (((m - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)))
          = |c (d + i.val)| *
              (Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((m - i.val : ℕ) : ℝ)) *
                Real.sqrt (((m - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ))) *
              μ i.val * w i := by ring
        _ = |c (d + i.val)| * ((m - i.val : ℕ) : ℝ) * μ i.val * w i := by rw [hsqrt_prod]
    · simp
  unfold tridiagApply
  rw [hleft, hright, ← add_mul]
  exact mul_le_mul_of_nonneg_right (hrow i) hwi.le

/-- Concrete rational primal weight vector `c44` for `(m, k) = (4, 4)` (worst-case cell in Moenius's
table, where `allC = 1 / π ≈ 0.318310`). Achieves `relCost > 0.36460` (`+14.54%` over `allC`). -/
noncomputable def c44 : ℕ → ℝ
  | 0 => 4083 / 10000
  | 1 => 1953 / 10000
  | 2 => 1511 / 10000
  | 3 => 467 / 1250
  | _ => 0

/-- Rational Schur multipliers `μ` for the four dominant `(s = 4, a = 0, b)` blocks of `(4, 4)`. -/
noncomputable def mu44_b0 : ℕ → ℝ
  | 0 => 153 / 250
  | 1 => 5671 / 10000
  | 2 => 5141 / 5000
  | 3 => 1869 / 1250
  | _ => 1

noncomputable def mu44_b1 : ℕ → ℝ
  | 0 => 2559 / 2000
  | 1 => 4671 / 2500
  | 2 => 11213 / 10000
  | _ => 1

noncomputable def mu44_b2 : ℕ → ℝ
  | 0 => 3189 / 2000
  | 1 => 7753 / 10000
  | _ => 1

noncomputable def mu44_b3 : ℕ → ℝ
  | 0 => 1 / 2
  | _ => 1

private lemma cell_4_4_dom_block (d : ℕ) (y : Fin ((4 - d) + 1) → ℝ) :
    sqNorm (tridiagApply (4 - d) (fun t => |c44 (d + t)| * spinWeight 4 t) y) ≤ sqNorm y := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | rfl | rfl | hd4
  · have h := rational_schur_tridiag_l2 (m := 4) (L := 4) le_rfl 0 (fun r => |c44 r|) mu44_b0 1
      (by norm_num) (fun t ht => by interval_cases t <;> norm_num [mu44_b0])
      (fun i => by fin_cases i <;> norm_num [c44, mu44_b0]) y
    simpa using h
  · have h := rational_schur_tridiag_l2 (m := 4) (L := 3) (by omega) 1 (fun r => |c44 r|) mu44_b1 1
      (by norm_num) (fun t ht => by interval_cases t <;> norm_num [mu44_b1])
      (fun i => by fin_cases i <;> norm_num [c44, mu44_b1]) y
    simpa using h
  · have h := rational_schur_tridiag_l2 (m := 4) (L := 2) (by omega) 2 (fun r => |c44 r|) mu44_b2 1
      (by norm_num) (fun t ht => by interval_cases t <;> norm_num [mu44_b2])
      (fun i => by fin_cases i <;> norm_num [c44, mu44_b2]) y
    simpa using h
  · have h := rational_schur_tridiag_l2 (m := 4) (L := 1) (by omega) 3 (fun r => |c44 r|) mu44_b3 1
      (by norm_num) (fun t ht => by interval_cases t; norm_num [mu44_b3])
      (fun i => by fin_cases i <;> norm_num [c44, mu44_b3]) y
    simpa using h
  · have hzero : ∀ i : Fin ((4 - d) + 1),
        tridiagApply (4 - d) (fun t => |c44 (d + t)| * spinWeight 4 t) y i = 0 := by
      intro i
      have hi : i.val = 0 := by omega
      unfold tridiagApply
      split_ifs <;> try omega
      norm_num
    unfold sqNorm
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hzero i]
    norm_num
    exact sq_nonneg _

/-- End-to-end Lean 4 certification that EVERY `(s, a, b)` block of `(m, k) = (4, 4)` under `c44`
has L2 operator norm `≤ 1`, combining `tridiag_entrywise_norm_le` and `rational_schur_tridiag_l2`
with zero square roots in the vertex checks! -/
theorem cell_4_4_all_blocks_norm_le_one {s a b : ℕ} (hs : s ≤ 4) (h2a : 2 * a ≤ s)
    (x : Fin (min (s - 2 * a) (4 - (a + b)) + 1) → ℝ) :
    sqNorm (tridiagApply (min (s - 2 * a) (4 - (a + b)))
      (fun t => c44 (a + b + t) * spinWeight (s - 2 * a) t) x) ≤ sqNorm x := by
  have hL : min (s - 2 * a) (4 - (a + b)) ≤ 4 - (a + b) := min_le_right _ _
  have hdom : sqNorm (tridiagApply (min (s - 2 * a) (4 - (a + b)))
      (fun t => c44 (a + b + t) * spinWeight (s - 2 * a) t) x) ≤
      sqNorm (tridiagApply (4 - (a + b))
      (fun t => |c44 (a + b + t)| * spinWeight 4 t) (padAbs hL x)) := by
    refine tridiag_entrywise_norm_le hL _ _ ?_ ?_ x
    · intro t _
      rw [abs_mul, abs_of_nonneg (spinWeight_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (spinWeight_mono (by omega) t) (abs_nonneg _)
    · intro t _
      exact mul_nonneg (abs_nonneg _) (spinWeight_nonneg _ _)
  exact hdom.trans ((cell_4_4_dom_block (a + b) (padAbs hL x)).trans (padAbs_sqNorm hL x).le)

/-- Strict `> +14.54%` asymptotic Johnson separation over Moenius's `relCost_floor_allC = 1 / π`
at `(m, k) = (4, 4)` using the rational Schur-certified witness `c44`. -/
theorem cell_4_4_strict_beats_allC :
    let H4 := (1 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2
    let F44 := (1 / 2 : ℝ) * (c44 0 / 2 + c44 1 / Real.sqrt 3 + c44 2 / Real.sqrt 2 + c44 3)
    (11454 / 10000 : ℝ) * (1 / Real.pi) < F44 / ((Real.pi / 4) * H4 / 2) := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hH : 0 < (1 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2 := by positivity
  have hs2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (14143 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv2_lo : (10000 / 14143 : ℝ) < (Real.sqrt 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs2]; linarith
  have hinv2_hi : (Real.sqrt 2)⁻¹ < (10000 / 14142 : ℝ) := by
    rw [inv_lt_comm₀ hs2 (by norm_num)]; linarith
  have hinv3_lo : (10000 / 17321 : ℝ) < (Real.sqrt 3)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs3]; linarith
  have hinv3_hi : (Real.sqrt 3)⁻¹ < (10000 / 17320 : ℝ) := by
    rw [inv_lt_comm₀ hs3 (by norm_num)]; linarith
  have hrhs :
      ((1 / 2 : ℝ) * (c44 0 / 2 + c44 1 / Real.sqrt 3 + c44 2 / Real.sqrt 2 + c44 3)) /
        ((Real.pi / 4) * ((1 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2) / 2) =
      (4 * (c44 0 / 2 + c44 1 / Real.sqrt 3 + c44 2 / Real.sqrt 2 + c44 3) /
        ((1 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2)) * (1 / Real.pi) := by
    field_simp [hpi.ne', hH.ne']
  rw [hrhs]
  refine mul_lt_mul_of_pos_right ?_ (one_div_pos.mpr hpi)
  rw [lt_div_iff₀ hH]
  simp only [c44, div_eq_mul_inv]
  linarith [hinv2_lo, hinv2_hi, hinv3_lo, hinv3_hi]

/-! ## 4. Exact closed-form `(2, 2)` Johnson optimum & strict separation from Moenius's `allD` -/

/-- Exact `(2, 2)` Johnson Bose–Mesner objective `F(c₀, c₁) = (1/2) (c₀ / √2 + c₁)` is bounded
above by `√3 / 4` for ALL signed `(c₀, c₁) ∈ ℝ²` satisfying `2 (c₀² + c₁²) ≤ 1`. -/
theorem cell_2_2_johnson_opt_le (c₀ c₁ : ℝ) (hnorm : 2 * (c₀ ^ 2 + c₁ ^ 2) ≤ 1) :
    (1 / 2 : ℝ) * (c₀ / Real.sqrt 2 + c₁) ≤ Real.sqrt 3 / 4 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcs : (c₀ / Real.sqrt 2 + c₁) ^ 2 ≤ (3 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by
    have hdiff : 0 ≤ (c₀ - c₁ / Real.sqrt 2) ^ 2 := sq_nonneg _
    have hexp : (c₀ / Real.sqrt 2 + c₁) ^ 2 + (c₀ - c₁ / Real.sqrt 2) ^ 2 =
        (3 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by
      have h1 : (c₀ / Real.sqrt 2) ^ 2 = c₀ ^ 2 / 2 := by rw [div_pow, hsq2]
      have h2 : (c₁ / Real.sqrt 2) ^ 2 = c₁ ^ 2 / 2 := by rw [div_pow, hsq2]
      calc (c₀ / Real.sqrt 2 + c₁) ^ 2 + (c₀ - c₁ / Real.sqrt 2) ^ 2
          = (c₀ / Real.sqrt 2) ^ 2 + c₁ ^ 2 + c₀ ^ 2 + (c₁ / Real.sqrt 2) ^ 2 := by ring
        _ = c₀ ^ 2 / 2 + c₁ ^ 2 + c₀ ^ 2 + c₁ ^ 2 / 2 := by rw [h1, h2]
        _ = (3 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2) := by ring
    linarith
  have hsq_le : ((1 / 2 : ℝ) * (c₀ / Real.sqrt 2 + c₁)) ^ 2 ≤ (Real.sqrt 3 / 4) ^ 2 := by
    have h3 : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, hsq3]; norm_num
    rw [h3]
    nlinarith [hcs, hnorm]
  by_cases hneg : (1 / 2 : ℝ) * (c₀ / Real.sqrt 2 + c₁) ≤ 0
  · exact hneg.trans (by positivity)
  · push Not at hneg
    nlinarith [hsq_le, hneg, hs3]

/-- Exact attainment of `√3 / 4` at `(c₀, c₁) = (1 / √6, 1 / √3)`. -/
theorem cell_2_2_johnson_opt_attained :
    let c₀ := 1 / Real.sqrt 6
    let c₁ := 1 / Real.sqrt 3
    2 * (c₀ ^ 2 + c₁ ^ 2) = 1 ∧ (1 / 2 : ℝ) * (c₀ / Real.sqrt 2 + c₁) = Real.sqrt 3 / 4 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have h12 : (6 : ℝ) * 2 = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rw [div_pow, div_pow, one_pow, hs6, hs3]; norm_num
  · have h3pos : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2pos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h6pos : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc (1 / 2 : ℝ) * ((1 / Real.sqrt 6) / Real.sqrt 2 + 1 / Real.sqrt 3)
        = (1 / 2 : ℝ) * (1 / (Real.sqrt 6 * Real.sqrt 2) + 1 / Real.sqrt 3) := by rw [div_div]
      _ = (1 / 2 : ℝ) * (1 / (2 * Real.sqrt 3) + 1 / Real.sqrt 3) := by rw [h23]
      _ = 3 / (4 * Real.sqrt 3) := by field_simp [h3pos]; ring
      _ = (Real.sqrt 3) ^ 2 / (4 * Real.sqrt 3) := by rw [hs3]
      _ = Real.sqrt 3 / 4 := by field_simp [h3pos]

/-- Strict separation at `(2, 2)` in Google's `relCost` normalization:
the exact asymptotic Johnson Bose–Mesner optimum `(√3 / 4) / ((π / 4) * (1 + 1/√2) / √2)`
is **strictly smaller** than Moenius's reveal floor `relCost_floor_allD(2, 2) = (1/2 + 1/π) / (1 + 1/√2)`. -/
theorem cell_2_2_strict_separation :
    (Real.sqrt 3 / 4) / ((Real.pi / 4) * (1 + 1 / Real.sqrt 2) / Real.sqrt 2) <
    (1 / 2 + 1 / Real.pi) / (1 + 1 / Real.sqrt 2) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hH : 0 < 1 + 1 / Real.sqrt 2 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hsqrt6_lt : Real.sqrt 6 < (2.45 : ℝ) := by
    have hsq : (6 : ℝ) < (2.45 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr hsq
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  -- Divide both sides by (1 + 1/√2) > 0: reduces to √6 / π < 1/2 + 1/π, i.e., √6 < π/2 + 1!
  have hlhs :
      (Real.sqrt 3 / 4) / ((Real.pi / 4) * (1 + 1 / Real.sqrt 2) / Real.sqrt 2) =
      (Real.sqrt 6 / Real.pi) / (1 + 1 / Real.sqrt 2) := by
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    field_simp [hH.ne', hpi.ne', hs2.ne']
    nlinarith [h6]
  rw [hlhs]
  refine div_lt_div_of_pos_right ?_ hH
  rw [div_lt_iff₀ hpi]
  have h1 : (1 / 2 + 1 / Real.pi) * Real.pi = Real.pi / 2 + 1 := by field_simp [hpi.ne']
  rw [h1]
  linarith [hpi_gt, hsqrt6_lt]

/-! ## 5. Uniform finite-`N` transfer & asymptotic `relCost` quantifier bridge -/

/-- Uniform finite-`N` transfer lemma covering `N`-dependent (possibly signed) coefficient vectors:
if `h_inf c ≥ √m * c_max`, `|h_N c - h_inf c| ≤ eps * c_max`, `|F_N c - F_inf c| ≤ zeta * c_max`,
and `h_N c ≤ 1`, then `F_N c ≤ (J_inf + zeta / √m) / (1 - eps / √m)`. -/
theorem uniform_finite_N_transfer {m_sqrt c_max h_N h_inf F_N F_inf J_inf eps zeta : ℝ}
    (hm : 0 < m_sqrt) (_hc : 0 ≤ c_max) (hJ : 0 ≤ J_inf) (heps0 : 0 ≤ eps) (hzeta0 : 0 ≤ zeta)
    (hcoerc : m_sqrt * c_max ≤ h_inf)
    (h1 : h_inf - eps * c_max ≤ h_N)
    (h2 : F_N ≤ F_inf + zeta * c_max)
    (hopt : F_inf ≤ J_inf * h_inf)
    (hfeas : h_N ≤ 1)
    (hdelta : eps / m_sqrt < 1) :
    F_N ≤ (J_inf + zeta / m_sqrt) / (1 - eps / m_sqrt) := by
  have h1md : 0 < 1 - eps / m_sqrt := by linarith
  have hcm : c_max ≤ h_inf / m_sqrt := (le_div_iff₀ hm).mpr (by linarith)
  have h_hinf_le : (1 - eps / m_sqrt) * h_inf ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hcm heps0
    have he : eps * (h_inf / m_sqrt) = (eps / m_sqrt) * h_inf := by ring
    linarith
  have hinf_ub : h_inf ≤ 1 / (1 - eps / m_sqrt) := (le_div_iff₀ h1md).mpr (by linarith)
  have hc_ub : c_max ≤ (1 / m_sqrt) / (1 - eps / m_sqrt) := by
    have hdiv : h_inf / m_sqrt ≤ (1 / (1 - eps / m_sqrt)) / m_sqrt :=
      div_le_div_of_nonneg_right hinf_ub hm.le
    have heq : (1 / (1 - eps / m_sqrt)) / m_sqrt = (1 / m_sqrt) / (1 - eps / m_sqrt) := by
      field_simp [hm.ne', h1md.ne']
    exact hcm.trans (hdiv.trans heq.le)
  have hzeta_le : zeta * c_max ≤ (zeta / m_sqrt) / (1 - eps / m_sqrt) := by
    have hmul := mul_le_mul_of_nonneg_left hc_ub hzeta0
    have heq : zeta * ((1 / m_sqrt) / (1 - eps / m_sqrt)) = (zeta / m_sqrt) / (1 - eps / m_sqrt) := by
      ring
    linarith
  have hJ_le : J_inf * h_inf ≤ J_inf / (1 - eps / m_sqrt) := by
    have hmul := mul_le_mul_of_nonneg_left hinf_ub hJ
    have heq : J_inf * (1 / (1 - eps / m_sqrt)) = J_inf / (1 - eps / m_sqrt) := by ring
    linarith
  have hsum : J_inf / (1 - eps / m_sqrt) + (zeta / m_sqrt) / (1 - eps / m_sqrt) =
      (J_inf + zeta / m_sqrt) / (1 - eps / m_sqrt) := by ring
  linarith

/-- Exact quantifier bridge matching `RelCostFloorAllC`'s non-strict asymptotic predicate:
if for every `ε > 0` the certified constant `r` eventually exceeds `L - ε`, then `L ≤ r`. -/
theorem asymptotic_relCost_le_of_eps (L r : ℝ) (h : ∀ ε > 0, L - ε ≤ r) : L ≤ r := by
  by_contra hlt
  push Not at hlt
  have heps : 0 < (L - r) / 2 := by linarith
  have hle := h ((L - r) / 2) heps
  linarith

end JointFindAllCore
