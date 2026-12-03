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
import FindAllGeneralFloor

/-!
# Flagship Unconditional Concrete Cell Floors Directly Against Google's `SolvesFindAll`

Instantiates our general unconditional Find-All theorems (`relCost_floor_rational_pivot` and
`relCost_floor_dimer_unconditional`) on two headline cells spanning both regimes of the 110-cell
open grid:

1. **`relCost_floor_16_16_unconditional`** (`k ≥ m` non-dimer regime):
     `(11774 / 10000 : ℝ) * ((2 / Real.pi) / Real.sqrt 16) < (F.relCost 16 16 : ℝ)`
   Strictly beats Moenius's `RelCostFloorAllC` by `> +17.74%` using a zero-sqrt, division-free
   rational pivot certificate across all 16 shifted blocks (136 quadratic inequalities checked in
   exact `ℕ` kernel arithmetic — no `native_decide`).

2. **`relCost_floor_1024_512_unconditional`** (`2 ≤ k ≤ m / 2` dimer regime, tightest cell):
     `(26229 / 1000000 : ℝ) < (F.relCost 1024 512 : ℝ)`
   Uses the skipped-vertex dimer indicator `r ≤ 215 ? even : odd` and an elementary midpoint
   telescoping upper bound on `groverHarmonicSqrtSum 512`. This proves `> 0.026229` (`> +31.84%`
   over `RelCostFloorAllC`, and `99.85%` of the `0.026269` 256-bit Arb limiting-program optimum
   using the `[58, 444]` witness). Compared against the external `0.026769` upper-bound reference
   (prior benchmark work, not proved in this module), `0.026229 / 0.026769 ≈ 97.98%`.
-/

open QuantumComputation.Specs Real
open scoped NNRat

namespace GroverParallel

/-! ### 1. General midpoint telescoping upper bound for `groverHarmonicSqrtSum` -/

/-- Elementary midpoint telescoping upper bound on `groverHarmonicSqrtSum k = ∑_{r=1}^k 1 / √r`:
for any `M ≤ k`,
  `groverHarmonicSqrtSum k ≤ groverHarmonicSqrtSum M + 2 * (√(k + 1/2) - √(M + 1/2))`.
Follows by induction from concavity of `√·`: `1 / √r ≤ 2 * (√(r + 1/2) - √(r - 1/2))`. -/
theorem harmonicSqrtSum_le_midpoint_tail (M k : ℕ) (hMk : M ≤ k) :
    groverHarmonicSqrtSum k ≤
      groverHarmonicSqrtSum M +
      2 * (Real.sqrt ((k : ℝ) + 1 / 2) - Real.sqrt ((M : ℝ) + 1 / 2)) := by
  induction k, hMk using Nat.le_induction with
  | base => simp
  | succ k hMk ih =>
    have hsplit : groverHarmonicSqrtSum (k + 1) =
        groverHarmonicSqrtSum k + 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      unfold groverHarmonicSqrtSum
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, add_comm]
    -- Elementary step: 1 / √(k + 1) ≤ 2 * (√(k + 3/2) - √(k + 1/2))
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1 / 2) - Real.sqrt ((k : ℝ) + 1 / 2)) := by
      set x : ℝ := (k : ℝ) + 1
      have hx : 1 ≤ x := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) = x := by push_cast; ring
      have ha_pos : 0 < x + 1 / 2 := by linarith
      have hb_pos : 0 < x - 1 / 2 := by linarith
      have hx_pos : 0 < x := by linarith
      have hsa : 0 < Real.sqrt (x + 1 / 2) := Real.sqrt_pos.mpr ha_pos
      have hsb : 0 < Real.sqrt (x - 1 / 2) := Real.sqrt_pos.mpr hb_pos
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have hsq_a : Real.sqrt (x + 1 / 2) * Real.sqrt (x + 1 / 2) = x + 1 / 2 :=
        Real.mul_self_sqrt ha_pos.le
      have hsq_b : Real.sqrt (x - 1 / 2) * Real.sqrt (x - 1 / 2) = x - 1 / 2 :=
        Real.mul_self_sqrt hb_pos.le
      have hsq_x : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      have hprod_le : Real.sqrt (x + 1 / 2) * Real.sqrt (x - 1 / 2) ≤ x := by
        have h1 : (Real.sqrt (x + 1 / 2) * Real.sqrt (x - 1 / 2)) ^ 2 ≤ x ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]
          nlinarith
        nlinarith [mul_nonneg hsa.le hsb.le]
      have hconc : Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2) ≤ 2 * Real.sqrt x := by
        have h1 : (Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2)) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by
          nlinarith [hsq_a, hsq_b, hsq_x, hprod_le]
        nlinarith
      have hdiff : (Real.sqrt (x + 1 / 2) - Real.sqrt (x - 1 / 2)) *
          (Real.sqrt (x + 1 / 2) + Real.sqrt (x - 1 / 2)) = 1 := by
        nlinarith [hsq_a, hsq_b]
      rw [hcast, show (k : ℝ) + 1 / 2 = x - 1 / 2 by simp only [x]; ring]
      rw [div_le_iff₀ hsx]
      have hsub_nn : 0 ≤ Real.sqrt (x + 1 / 2) - Real.sqrt (x - 1 / 2) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left hconc hsub_nn, hdiff]
    rw [hsplit]
    linarith

/-! ### 2. Unconditional `(16, 16)` floor (`> +17.74%` over `RelCostFloorAllC`) -/

private def c16NumList : List ℕ :=
  [249986, 0, 148585, 11209, 108926, 29075, 82286, 47112, 66758, 62417, 57412, 75341, 41003, 93451, 14840, 113887]

private def p16RowsList : List (List ℕ) :=
[
  [100000, 11, 100000, 7274, 91018, 21785, 74389, 36285, 55957, 42656, 36067, 39683, 14175, 38324, 4292, 84606, 75471],
  [100000, 100000, 33767, 98437, 37323, 86410, 48283, 67821, 52687, 46760, 50656, 26043, 61266, 25877, 96425, 59646],
  [100000, 64675, 99417, 49875, 91186, 55447, 73580, 57602, 51303, 53741, 26064, 57427, 8756, 86921, 37328],
  [100000, 99798, 64333, 94481, 62734, 78771, 62659, 56476, 57978, 29509, 60118, 4124, 67959, 755],
  [100000, 81016, 96869, 70642, 83661, 68037, 62207, 62909, 35034, 65447, 6593, 77954, 169],
  [100000, 98647, 79408, 88260, 73742, 68301, 68149, 41695, 70967, 11397, 86473, 1005],
  [100000, 89166, 92532, 79771, 74604, 73490, 49022, 75992, 17256, 90811, 21],
  [100000, 96448, 86137, 81003, 78840, 56801, 80464, 24026, 93400, 15],
  [100000, 92869, 87414, 84162, 64928, 84463, 31759, 95146, 1850],
  [100000, 93766, 89454, 73349, 88080, 40510, 96412, 5829],
  [100000, 94726, 82023, 91391, 50310, 97373, 12086],
  [100000, 90917, 94452, 61166, 98127, 20693],
  [100000, 97310, 73076, 98734, 31689],
  [100000, 86027, 99232, 45103],
  [100000, 99647, 60951],
  [100000, 79247]
]

private def c16Num (r : ℕ) : ℕ := c16NumList.getD r 0
private def p16Num (b t : ℕ) : ℕ := (p16RowsList.getD b []).getD t 0

private def checkBlock16 (b : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
      let pt := p16Num b t
      let pt1 := p16Num b (t + 1)
      let ct := c16Num (b + t)
      decide (0 < pt) && decide (pt1 ≤ 100000) &&
      decide (ct * ct * ((t + 1) * (16 - t)) * 10000000000 ≤
        pt * (100000 - pt1) * 1000000000000) &&
      checkBlock16 b t

private def checkAllBlocks16 : ℕ → Bool
  | 0 => true
  | b + 1 =>
      decide (p16Num b 0 ≤ 100000) &&
      checkBlock16 b (16 - b) &&
      checkAllBlocks16 b

private lemma checkAllBlocks16_ok : checkAllBlocks16 16 = true := by decide

private lemma checkAllBlocks16_mem :
    ∀ B, checkAllBlocks16 B = true → ∀ b < B,
      p16Num b 0 ≤ 100000 ∧ checkBlock16 b (16 - b) = true := by
  intro B
  induction B with
  | zero => intro _ b hb; omega
  | succ B ih =>
    intro h b hb
    simp only [checkAllBlocks16, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 b hlt
    · exact h.1

private lemma checkBlock16_mem (b : ℕ) :
    ∀ L, checkBlock16 b L = true → ∀ t < L,
      0 < p16Num b t ∧ p16Num b (t + 1) ≤ 100000 ∧
      c16Num (b + t) * c16Num (b + t) * ((t + 1) * (16 - t)) * 10000000000 ≤
        p16Num b t * (100000 - p16Num b (t + 1)) * 1000000000000 := by
  intro L
  induction L with
  | zero => intro _ t ht; omega
  | succ L ih =>
    intro h t ht
    simp only [checkBlock16, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact ih h.2 t hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private noncomputable def c16Real (r : ℕ) : ℝ := (c16Num r : ℝ) / (1000000 : ℝ)
private noncomputable def p16Real (b t : ℕ) : ℝ := (p16Num b t : ℝ) / (100000 : ℝ)

private def sq16LoList : List ℕ :=
  [0, 100000, 141421, 173205, 200000, 223606, 244948, 264575, 282842, 300000, 316227, 331662, 346410, 360555, 374165, 387298, 400000]

private def sq16HiList : List ℕ :=
  [0, 100000, 141422, 173206, 200000, 223607, 244949, 264576, 282843, 300000, 316228, 331663, 346411, 360556, 374166, 387299, 400000]

private def sq16Lo (d : ℕ) : ℕ := sq16LoList.getD d 1
private def sq16Hi (d : ℕ) : ℕ := sq16HiList.getD d 1

private def checkSq16 : ℕ → Bool
  | 0 => true
  | d + 1 =>
      let lo := sq16Lo (d + 1)
      let hi := sq16Hi (d + 1)
      decide (0 < lo) &&
      decide (lo * lo ≤ (d + 1) * 10000000000) &&
      decide ((d + 1) * 10000000000 ≤ hi * hi) &&
      checkSq16 d

private lemma checkSq16_ok : checkSq16 16 = true := by decide

private lemma checkSq16_mem :
    ∀ D, checkSq16 D = true → ∀ d, 1 ≤ d → d ≤ D →
      0 < sq16Lo d ∧ sq16Lo d * sq16Lo d ≤ d * 10000000000 ∧
      d * 10000000000 ≤ sq16Hi d * sq16Hi d := by
  intro D
  induction D with
  | zero => intro _ d hd1 hd2; omega
  | succ D ih =>
    intro h d hd1 hd2
    simp only [checkSq16, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.le_succ_iff_eq_or_le.mp hd2 with rfl | hle
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 d hd1 hle

private lemma sq16_bounds (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 16) :
    ((sq16Lo d : ℝ) / (100000 : ℝ)) ≤ Real.sqrt (d : ℝ) ∧
    Real.sqrt (d : ℝ) ≤ ((sq16Hi d : ℝ) / (100000 : ℝ)) ∧
    0 < ((sq16Lo d : ℝ) / (100000 : ℝ)) := by
  obtain ⟨hpos, hlo, hhi⟩ := checkSq16_mem 16 checkSq16_ok d hd1 hd2
  have hloR : ((sq16Lo d : ℝ) / (100000 : ℝ)) ^ 2 ≤ (d : ℝ) := by
    have h1 : ((sq16Lo d * sq16Lo d : ℕ) : ℝ) ≤ ((d * 10000000000 : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at h1
    rw [div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < (100000 : ℝ) ^ 2)]
    linarith
  have hhiR : (d : ℝ) ≤ ((sq16Hi d : ℝ) / (100000 : ℝ)) ^ 2 := by
    have h1 : ((d * 10000000000 : ℕ) : ℝ) ≤ ((sq16Hi d * sq16Hi d : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at h1
    rw [div_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < (100000 : ℝ) ^ 2)]
    linarith
  have hlo_pos : 0 < ((sq16Lo d : ℝ) / (100000 : ℝ)) := by
    have : (0 : ℝ) < (sq16Lo d : ℝ) := by exact_mod_cast hpos
    positivity
  have hhi_nn : 0 ≤ ((sq16Hi d : ℝ) / (100000 : ℝ)) := by positivity
  refine ⟨?_, ?_, hlo_pos⟩
  · exact (Real.le_sqrt hlo_pos.le (Nat.cast_nonneg d)).mpr hloR
  · exact (Real.sqrt_le_iff).mpr ⟨hhi_nn, hhiR⟩

/-- **Flagship unconditional `(16, 16)` floor (`k ≥ m` non-dimer regime) directly against `SolvesFindAll`:**
Strictly beats `RelCostFloorAllC` (`(2 / π) / √16 = 1 / (2 π)`) by `> +17.74%`, using a zero-sqrt,
division-free rational pivot certificate across all 16 shifted blocks. -/
theorem relCost_floor_16_16_unconditional (F : FindAllFiller) (hF : SolvesFindAll F)
    (hcell : F.cells 16 16 = true) :
    (11774 / 10000 : ℝ) * ((2 / Real.pi) / Real.sqrt (16 : ℝ)) < (F.relCost 16 16 : ℝ) := by
  have hgen := relCost_floor_rational_pivot F hF 16 16 (by omega) (by omega) hcell
    c16Real (fun _ _ => by unfold c16Real; positivity) 1 (by norm_num) p16Real
    (fun b hb => by
      obtain ⟨hp0, _⟩ := checkAllBlocks16_mem 16 checkAllBlocks16_ok b hb
      unfold p16Real
      rw [div_le_one (by norm_num : (0 : ℝ) < (100000 : ℝ))]
      exact_mod_cast hp0)
    (fun b hb t ht => by
      obtain ⟨_, hblk⟩ := checkAllBlocks16_mem 16 checkAllBlocks16_ok b hb
      have ht' : t < 16 - b := by omega
      obtain ⟨hpt, _, _⟩ := checkBlock16_mem b (16 - b) hblk t ht'
      unfold p16Real
      have : (0 : ℝ) < (p16Num b t : ℝ) := by exact_mod_cast hpt
      positivity)
    (fun _ _ => by unfold p16Real; positivity)
    (fun b hb t ht => by
      obtain ⟨_, hblk⟩ := checkAllBlocks16_mem 16 checkAllBlocks16_ok b hb
      have ht' : t < 16 - b := by omega
      obtain ⟨_, hpt1_le, hineq⟩ := checkBlock16_mem b (16 - b) hblk t ht'
      unfold c16Real p16Real
      have hcast :
          ((c16Num (b + t) * c16Num (b + t) * ((t + 1) * (16 - t)) * 10000000000 : ℕ) : ℝ) ≤
          ((p16Num b t * (100000 - p16Num b (t + 1)) * 1000000000000 : ℕ) : ℝ) := by
        exact_mod_cast hineq
      push_cast [Nat.cast_sub hpt1_le] at hcast ⊢
      have hsq : ((c16Num (b + t) : ℝ) / (1000000 : ℝ)) ^ 2 =
          ((c16Num (b + t) : ℝ) * (c16Num (b + t) : ℝ)) / (1000000000000 : ℝ) := by ring
      have hrhs : ((p16Num b t : ℝ) / (100000 : ℝ)) * (1 - (p16Num b (t + 1) : ℝ) / (100000 : ℝ)) =
          ((p16Num b t : ℝ) * ((100000 : ℝ) - (p16Num b (t + 1) : ℝ))) / (10000000000 : ℝ) := by ring
      rw [hsq, hrhs]
      linarith)
  rw [one_mul] at hgen
  have hH_le : groverHarmonicSqrtSum 16 ≤
      ∑ d ∈ Finset.Icc 1 16, (100000 : ℝ) / (sq16Lo d : ℝ) := by
    unfold groverHarmonicSqrtSum
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hlo, _, hlo_pos⟩ := sq16_bounds d hd1 hd2
    have h1 : 1 / Real.sqrt (d : ℝ) ≤ 1 / ((sq16Lo d : ℝ) / (100000 : ℝ)) :=
      one_div_le_one_div_of_le hlo_pos hlo
    have h2 : 1 / ((sq16Lo d : ℝ) / (100000 : ℝ)) = (100000 : ℝ) / (sq16Lo d : ℝ) := by
      rw [one_div_div]
    linarith
  have hF_ge :
      ∑ r ∈ Finset.range 16, (c16Num r : ℝ) * (100000 : ℝ) / (2 * (1000000 : ℝ) * (sq16Hi (16 - r) : ℝ)) ≤
      ∑ r ∈ Finset.range 16, c16Real r / (2 * Real.sqrt (((16 : ℕ) : ℝ) - (r : ℝ))) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr16 : r < 16 := Finset.mem_range.mp hr
    obtain ⟨_, hhi, _⟩ := sq16_bounds (16 - r) (by omega) (by omega)
    have hsub : (((16 : ℕ) : ℝ) - (r : ℝ)) = ((16 - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr16.le]
    rw [hsub]
    have hsq_pos : 0 < Real.sqrt ((16 - r : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 16 - r))
    have hhi_pos : 0 < (sq16Hi (16 - r) : ℝ) / (100000 : ℝ) := lt_of_lt_of_le hsq_pos hhi
    have hc_nn : 0 ≤ c16Real r := by unfold c16Real; positivity
    have h1 : c16Real r / (2 * ((sq16Hi (16 - r) : ℝ) / (100000 : ℝ))) ≤
        c16Real r / (2 * Real.sqrt ((16 - r : ℕ) : ℝ)) := by
      refine div_le_div_of_nonneg_left hc_nn (by positivity) (by linarith)
    have h2 : c16Real r / (2 * ((sq16Hi (16 - r) : ℝ) / (100000 : ℝ))) =
        (c16Num r : ℝ) * (100000 : ℝ) / (2 * (1000000 : ℝ) * (sq16Hi (16 - r) : ℝ)) := by
      unfold c16Real
      have hhi_ne : (sq16Hi (16 - r) : ℝ) ≠ 0 := by
        intro hz; rw [hz, zero_div] at hhi_pos; exact lt_irrefl _ hhi_pos
      field_simp [hhi_ne]
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq16N : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by simpa only [Nat.cast_ofNat] using hsq16
  have hHpos : 0 < groverHarmonicSqrtSum 16 := by
    unfold groverHarmonicSqrtSum
    refine Finset.sum_pos (fun d hd => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    positivity
  have hrat :
      (11774 / 10000 : ℝ) * (∑ d ∈ Finset.Icc 1 16, (100000 : ℝ) / (sq16Lo d : ℝ)) <
      32 * (∑ r ∈ Finset.range 16, (c16Num r : ℝ) * (100000 : ℝ) / (2 * (1000000 : ℝ) * (sq16Hi (16 - r) : ℝ))) := by
    have hIcc16 : Finset.Icc 1 16 =
        ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Finset ℕ) := by decide
    rw [hIcc16]
    norm_num [Finset.sum_range_succ, sq16Lo, sq16LoList, sq16Hi, sq16HiList, c16Num, c16NumList]
  have hstrict :
      (11774 / 10000 : ℝ) * ((2 / Real.pi) / Real.sqrt (16 : ℝ)) <
      (∑ r ∈ Finset.range 16, c16Real r / (2 * Real.sqrt (((16 : ℕ) : ℝ) - (r : ℝ)))) /
        ((Real.pi / 4) * groverHarmonicSqrtSum 16 / Real.sqrt ((16 : ℕ) : ℝ)) := by
    rw [hsq16, hsq16N]
    have hden_pos : 0 < (Real.pi / 4) * groverHarmonicSqrtSum 16 / 4 := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hsimp :
        (11774 / 10000 : ℝ) * (2 / Real.pi / 4) * ((Real.pi / 4) * groverHarmonicSqrtSum 16 / 4) =
        ((11774 / 10000 : ℝ) * groverHarmonicSqrtSum 16) / 32 := by
      field_simp [hpi.ne']; ring
    rw [hsimp]
    linarith [hH_le, hF_ge, hrat]
  exact hstrict.trans_le hgen

/-! ### 3. Unconditional `(1024, 512)` floor (`> 0.026229` dimer witness vs `0.026269` Arb opt) -/

/-- Optimal skipped-vertex dimer indicator for `(1024, 512)`:
even indices `0, 2, ..., 214`, then skip `215, 216`, then odd indices `217, 219, ..., 511`. -/
def ind1024_512 (r : ℕ) : Bool :=
  if r ≤ 215 then r % 2 == 0 else r % 2 == 1

theorem ind1024_512_disjoint (r : ℕ) :
    (ind1024_512 r && ind1024_512 (r + 1)) = false := by
  unfold ind1024_512
  split_ifs <;> simp <;> omega

private def dimerChunk0 : List (ℕ × ℕ) :=
[
  (0, 13810), (2, 7997), (4, 6212), (6, 5266), (8, 4658), (10, 4226), (12, 3898), (14, 3640),
  (16, 3430), (18, 3254), (20, 3104), (22, 2975), (24, 2862), (26, 2763), (28, 2674), (30, 2594),
  (32, 2522), (34, 2457), (36, 2397), (38, 2342), (40, 2291), (42, 2244), (44, 2201), (46, 2160),
  (48, 2122), (50, 2087), (52, 2054), (54, 2023), (56, 1993), (58, 1965), (60, 1939), (62, 1914),
  (64, 1891), (66, 1869), (68, 1847), (70, 1827), (72, 1808), (74, 1790), (76, 1772), (78, 1755),
  (80, 1739), (82, 1724), (84, 1710), (86, 1696), (88, 1682), (90, 1669), (92, 1657), (94, 1645),
  (96, 1634), (98, 1623), (100, 1612), (102, 1602), (104, 1592), (106, 1583), (108, 1574), (110, 1565),
  (112, 1557), (114, 1549), (116, 1541), (118, 1534), (120, 1527), (122, 1520), (124, 1513), (126, 1507)
]

private def dimerChunk1 : List (ℕ × ℕ) :=
[
  (128, 1501), (130, 1495), (132, 1489), (134, 1483), (136, 1478), (138, 1473), (140, 1468), (142, 1463),
  (144, 1459), (146, 1454), (148, 1450), (150, 1446), (152, 1442), (154, 1439), (156, 1435), (158, 1432),
  (160, 1429), (162, 1425), (164, 1423), (166, 1420), (168, 1417), (170, 1415), (172, 1412), (174, 1410),
  (176, 1408), (178, 1406), (180, 1404), (182, 1402), (184, 1400), (186, 1399), (188, 1397), (190, 1396),
  (192, 1395), (194, 1393), (196, 1392), (198, 1391), (200, 1391), (202, 1390), (204, 1389), (206, 1389),
  (208, 1388), (210, 1388), (212, 1388), (214, 1388), (217, 1388), (219, 1388), (221, 1388), (223, 1388),
  (225, 1389), (227, 1389), (229, 1390), (231, 1390), (233, 1391), (235, 1392), (237, 1393), (239, 1394),
  (241, 1395), (243, 1396), (245, 1398), (247, 1399), (249, 1400), (251, 1402), (253, 1404), (255, 1405)
]

private def dimerChunk2 : List (ℕ × ℕ) :=
[
  (257, 1407), (259, 1409), (261, 1411), (263, 1413), (265, 1416), (267, 1418), (269, 1420), (271, 1423),
  (273, 1425), (275, 1428), (277, 1431), (279, 1434), (281, 1437), (283, 1440), (285, 1443), (287, 1447),
  (289, 1450), (291, 1453), (293, 1457), (295, 1461), (297, 1465), (299, 1469), (301, 1473), (303, 1477),
  (305, 1481), (307, 1486), (309, 1490), (311, 1495), (313, 1500), (315, 1505), (317, 1510), (319, 1515),
  (321, 1520), (323, 1526), (325, 1531), (327, 1537), (329, 1543), (331, 1549), (333, 1555), (335, 1562),
  (337, 1568), (339, 1575), (341, 1582), (343, 1589), (345, 1596), (347, 1603), (349, 1611), (351, 1619),
  (353, 1627), (355, 1635), (357, 1643), (359, 1652), (361, 1661), (363, 1670), (365, 1679), (367, 1688),
  (369, 1698), (371, 1708), (373, 1718), (375, 1729), (377, 1740), (379, 1751), (381, 1762), (383, 1774)
]

private def dimerChunk3 : List (ℕ × ℕ) :=
[
  (385, 1786), (387, 1799), (389, 1811), (391, 1824), (393, 1838), (395, 1852), (397, 1866), (399, 1881),
  (401, 1896), (403, 1912), (405, 1928), (407, 1945), (409, 1962), (411, 1979), (413, 1998), (415, 2017),
  (417, 2036), (419, 2057), (421, 2078), (423, 2099), (425, 2122), (427, 2145), (429, 2170), (431, 2195),
  (433, 2221), (435, 2248), (437, 2277), (439, 2306), (441, 2337), (443, 2370), (445, 2404), (447, 2439),
  (449, 2476), (451, 2515), (453, 2556), (455, 2600), (457, 2646), (459, 2694), (461, 2745), (463, 2800),
  (465, 2857), (467, 2919), (469, 2985), (471, 3056), (473, 3133), (475, 3215), (477, 3305), (479, 3403),
  (481, 3510), (483, 3628), (485, 3760), (487, 3906), (489, 4072), (491, 4261), (493, 4479), (495, 4734),
  (497, 5040), (499, 5413), (501, 5884), (503, 6504), (505, 7375), (507, 8726), (509, 11265), (511, 19512)
]

private def strictIncRange (hi : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | lo, p :: t => decide (lo ≤ p.1) && decide (p.1 < hi) && strictIncRange hi (p.1 + 1) t

private def checkDimerEntries : List (ℕ × ℕ) → Bool
  | [] => true
  | (r, a) :: t =>
      decide (r < 512) && ind1024_512 r &&
      decide (a * a * ((512 - r) * (r + 1) * (1024 - r)) ≤ 100000000000000) &&
      checkDimerEntries t

private def sumSnd : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, a) :: t => a + sumSnd t

private lemma chunk0_inc : strictIncRange 127 0 dimerChunk0 = true := by decide
private lemma chunk1_inc : strictIncRange 256 127 dimerChunk1 = true := by decide
private lemma chunk2_inc : strictIncRange 384 256 dimerChunk2 = true := by decide
private lemma chunk3_inc : strictIncRange 512 384 dimerChunk3 = true := by decide

private lemma chunk0_chk : checkDimerEntries dimerChunk0 = true := by decide
private lemma chunk1_chk : checkDimerEntries dimerChunk1 = true := by decide
private lemma chunk2_chk : checkDimerEntries dimerChunk2 = true := by decide
private lemma chunk3_chk : checkDimerEntries dimerChunk3 = true := by decide

private lemma chunk0_sum : sumSnd dimerChunk0 = 161188 := by decide
private lemma chunk1_sum : sumSnd dimerChunk1 = 90531 := by decide
private lemma chunk2_sum : sumSnd dimerChunk2 = 98690 := by decide
private lemma chunk3_sum : sumSnd dimerChunk3 = 213772 := by decide

private lemma strictIncRange_bounds :
    ∀ hi l lo, strictIncRange hi lo l = true → ∀ p ∈ l, lo ≤ p.1 ∧ p.1 < hi
  | _, [], _, _, _, hp => nomatch hp
  | hi, p :: t, lo, h, q, hq => by
      simp only [strictIncRange, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hq with rfl | hqt
      · exact h.1
      · have h2 := strictIncRange_bounds hi t (p.1 + 1) h.2 q hqt
        exact ⟨by omega, h2.2⟩

private lemma strictIncRange_nodup :
    ∀ hi l lo, strictIncRange hi lo l = true → (l.map Prod.fst).Nodup
  | _, [], _, _ => List.nodup_nil
  | hi, p :: t, lo, h => by
      simp only [strictIncRange, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, strictIncRange_nodup hi t (p.1 + 1) h.2⟩
      intro hmem
      obtain ⟨q, hqt, hqp⟩ := List.mem_map.mp hmem
      have hge := (strictIncRange_bounds hi t (p.1 + 1) h.2 q hqt).1
      omega

private lemma checkDimerEntries_mem :
    ∀ l, checkDimerEntries l = true → ∀ p ∈ l,
      p.1 < 512 ∧ ind1024_512 p.1 = true ∧
      p.2 * p.2 * ((512 - p.1) * (p.1 + 1) * (1024 - p.1)) ≤ 100000000000000
  | [], _, _, hp => nomatch hp
  | (r, a) :: t, h, q, hq => by
      simp only [checkDimerEntries, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hq with rfl | hqt
      · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
      · exact checkDimerEntries_mem t h.2 q hqt

private lemma list_sumSnd_le_toFinset_sum (f : ℕ → ℝ) :
    ∀ l : List (ℕ × ℕ),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, (p.2 : ℝ) / (2 * (10000000 : ℝ)) ≤ f p.1) →
      (sumSnd l : ℝ) / (2 * (10000000 : ℝ)) ≤ ∑ r ∈ (l.map Prod.fst).toFinset, f r
  | [], _, _ => by simp [sumSnd]
  | (r, a) :: t, hnd, hbd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      have hnot : r ∉ (t.map Prod.fst).toFinset := by
        simpa [List.mem_toFinset] using hnd.1
      rw [List.map_cons, List.toFinset_cons, Finset.sum_insert hnot]
      simp only [sumSnd, Nat.cast_add, add_div]
      refine add_le_add (hbd (r, a) (List.mem_cons_self ..)) ?_
      exact list_sumSnd_le_toFinset_sum f t hnd.2 fun p hp => hbd p (List.mem_cons_of_mem _ hp)

private lemma chunk_bound_in_Ico (f : ℕ → ℝ) (hf_nn : ∀ r, 0 ≤ f r)
    (lo hi : ℕ) (l : List (ℕ × ℕ))
    (hinc : strictIncRange hi lo l = true)
    (hchk : checkDimerEntries l = true)
    (hbd : ∀ p ∈ l, (p.2 : ℝ) / (2 * (10000000 : ℝ)) ≤ f p.1) :
    (sumSnd l : ℝ) / (2 * (10000000 : ℝ)) ≤
      ∑ r ∈ Finset.Ico lo hi, if ind1024_512 r then f r else 0 := by
  have hlist := list_sumSnd_le_toFinset_sum f l (strictIncRange_nodup hi l lo hinc) hbd
  have hsub : (l.map Prod.fst).toFinset ⊆ Finset.Ico lo hi := by
    intro r hr
    rw [List.mem_toFinset] at hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := strictIncRange_bounds hi l lo hinc p hp
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  refine hlist.trans ?_
  calc ∑ r ∈ (l.map Prod.fst).toFinset, f r
      = ∑ r ∈ (l.map Prod.fst).toFinset, if ind1024_512 r then f r else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [List.mem_toFinset] at hr
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          have hind := (checkDimerEntries_mem l hchk p hp).2.1
          simp [hind]
    _ ≤ ∑ r ∈ Finset.Ico lo hi, if ind1024_512 r then f r else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by
            split_ifs
            · exact hf_nn r
            · exact le_rfl

/-- **Flagship unconditional `(1024, 512)` floor directly against `SolvesFindAll`:**
Certifies `(26229 / 1000000 : ℝ) < (F.relCost 1024 512 : ℝ)` (`> +31.84%` over `RelCostFloorAllC`,
reaching `99.85%` of the `0.026269` 256-bit Arb limiting-program optimum and `97.98%` of the
external `0.026769` upper-bound reference, which is not proved in this module). -/
theorem relCost_floor_1024_512_unconditional (F : FindAllFiller) (hF : SolvesFindAll F)
    (hcell : F.cells 1024 512 = true) :
    (26229 / 1000000 : ℝ) < (F.relCost 1024 512 : ℝ) := by
  have hgen := relCost_floor_dimer_unconditional F hF 1024 512 (by omega) (by omega) (by omega)
    hcell ind1024_512 ind1024_512_disjoint
  let f : ℕ → ℝ := fun r =>
    1 / (2 * Real.sqrt (((512 : ℝ) - r) * (((r + 1 : ℕ) : ℝ) * ((1024 - r : ℕ) : ℝ))))
  have hf_nn : ∀ r, 0 ≤ f r := fun r => by dsimp only [f]; positivity
  have hterm_bd : ∀ p : ℕ × ℕ,
      p.1 < 512 →
      p.2 * p.2 * ((512 - p.1) * (p.1 + 1) * (1024 - p.1)) ≤ 100000000000000 →
      (p.2 : ℝ) / (2 * (10000000 : ℝ)) ≤ f p.1 := by
    intro p hr512 hineq
    dsimp only [f]
    have hsub512 : (512 : ℝ) - (p.1 : ℝ) = ((512 - p.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr512.le]; norm_num
    rw [hsub512]
    set P : ℕ := (512 - p.1) * (p.1 + 1) * (1024 - p.1)
    have hPpos : 0 < P := by
      have h1 : 0 < 512 - p.1 := by omega
      have h2 : 0 < p.1 + 1 := Nat.succ_pos _
      have h3 : 0 < 1024 - p.1 := by omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hPcast :
        ((512 - p.1 : ℕ) : ℝ) * (((p.1 + 1 : ℕ) : ℝ) * ((1024 - p.1 : ℕ) : ℝ)) = (P : ℝ) := by
      simp only [P, Nat.cast_mul]; ring
    rw [hPcast]
    have hsqP : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hPpos)
    have hsq_le : ((p.2 : ℝ) * Real.sqrt (P : ℝ)) ≤ (10000000 : ℝ) := by
      have h1 : ((p.2 * p.2 * P : ℕ) : ℝ) ≤ ((100000000000000 : ℕ) : ℝ) := by exact_mod_cast hineq
      push_cast at h1
      have h2 : ((p.2 : ℝ) * Real.sqrt (P : ℝ)) ^ 2 ≤ (10000000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
        linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg p.2) hsqP.le]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (10000000 : ℝ)) (by positivity)]
    linarith
  -- Step A: Combine the 4 depth-64 chunk bounds across disjoint intervals partitioning range 512
  have hc0 := chunk_bound_in_Ico f hf_nn 0 127 dimerChunk0
    chunk0_inc chunk0_chk fun p hp =>
      let h := checkDimerEntries_mem dimerChunk0 chunk0_chk p hp
      hterm_bd p h.1 h.2.2
  have hc1 := chunk_bound_in_Ico f hf_nn 127 256 dimerChunk1
    chunk1_inc chunk1_chk fun p hp =>
      let h := checkDimerEntries_mem dimerChunk1 chunk1_chk p hp
      hterm_bd p h.1 h.2.2
  have hc2 := chunk_bound_in_Ico f hf_nn 256 384 dimerChunk2
    chunk2_inc chunk2_chk fun p hp =>
      let h := checkDimerEntries_mem dimerChunk2 chunk2_chk p hp
      hterm_bd p h.1 h.2.2
  have hc3 := chunk_bound_in_Ico f hf_nn 384 512 dimerChunk3
    chunk3_inc chunk3_chk fun p hp =>
      let h := checkDimerEntries_mem dimerChunk3 chunk3_chk p hp
      hterm_bd p h.1 h.2.2
  rw [chunk0_sum] at hc0
  rw [chunk1_sum] at hc1
  rw [chunk2_sum] at hc2
  rw [chunk3_sum] at hc3
  let g : ℕ → ℝ := fun r => if ind1024_512 r then f r else 0
  have hpart :
      ∑ r ∈ Finset.range 512, g r =
      (∑ r ∈ Finset.Ico 0 127, g r) +
      (∑ r ∈ Finset.Ico 127 256, g r) +
      (∑ r ∈ Finset.Ico 256 384, g r) +
      (∑ r ∈ Finset.Ico 384 512, g r) := by
    rw [Finset.range_eq_Ico]
    rw [Finset.sum_Ico_consecutive g (by omega : 0 ≤ 127) (by omega : 127 ≤ 256)]
    rw [Finset.sum_Ico_consecutive g (by omega : 0 ≤ 256) (by omega : 256 ≤ 384)]
    rw [Finset.sum_Ico_consecutive g (by omega : 0 ≤ 384) (by omega : 384 ≤ 512)]
  have hnum_le :
      (564181 : ℝ) / (2 * (10000000 : ℝ)) ≤
      ∑ r ∈ Finset.range 512, if ind1024_512 r then f r else 0 := by
    change (564181 : ℝ) / (2 * (10000000 : ℝ)) ≤ ∑ r ∈ Finset.range 512, g r
    rw [hpart]
    have hsum_cast :
        (564181 : ℝ) / (2 * (10000000 : ℝ)) =
        ((161188 : ℕ) : ℝ) / (2 * (10000000 : ℝ)) +
        ((90531 : ℕ) : ℝ) / (2 * (10000000 : ℝ)) +
        ((98690 : ℕ) : ℝ) / (2 * (10000000 : ℝ)) +
        ((213772 : ℕ) : ℝ) / (2 * (10000000 : ℝ)) := by norm_num
    rw [hsum_cast]
    linarith [hc0, hc1, hc2, hc3]
  -- Step B: Upper-bound groverHarmonicSqrtSum 512 using M = 4 midpoint telescoping
  have hH_le : groverHarmonicSqrtSum 512 ≤
      (1 : ℝ) + 100000 / 141421 + 100000 / 173205 + 1 / 2 +
      2 * (2263847 / 100000 - 2121320 / 1000000) := by
    have hmid := harmonicSqrtSum_le_midpoint_tail 4 512 (by omega)
    have hH4 : groverHarmonicSqrtSum 4 = (1 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2 := by
      unfold groverHarmonicSqrtSum
      have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_one, h4, div_one]; ring
    have hs2_lo : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hs3_lo : (173205 / 100000 : ℝ) ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hinv2 : 1 / Real.sqrt 2 ≤ 100000 / 141421 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 141421 / 100000) hs2_lo
      linarith [show (1 : ℝ) / (141421 / 100000 : ℝ) = 100000 / 141421 by norm_num]
    have hinv3 : 1 / Real.sqrt 3 ≤ 100000 / 173205 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 173205 / 100000) hs3_lo
      linarith [show (1 : ℝ) / (173205 / 100000 : ℝ) = 100000 / 173205 by norm_num]
    have hs512_hi : Real.sqrt (((512 : ℕ) : ℝ) + 1 / 2) ≤ 2263847 / 100000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hs45_lo : (2121320 / 1000000 : ℝ) ≤ Real.sqrt (((4 : ℕ) : ℝ) + 1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [hH4] at hmid
    linarith
  -- Step C: Combine with π < 3.141593 (Real.pi_lt_d6) and √1024 = 32
  have hpi_ub : Real.pi < 3141593 / 1000000 := by
    have := Real.pi_lt_d6
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq1024 : Real.sqrt ((1024 : ℕ) : ℝ) = 32 := by
    rw [Nat.cast_ofNat, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hHpos : 0 < groverHarmonicSqrtSum 512 := by
    unfold groverHarmonicSqrtSum
    refine Finset.sum_pos (fun d hd => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    positivity
  rw [hsq1024] at hgen
  have hden_pos : 0 < (Real.pi / 4) * groverHarmonicSqrtSum 512 / 32 := by positivity
  have hstrict :
      (26229 / 1000000 : ℝ) <
      (∑ r ∈ Finset.range 512, if ind1024_512 r then f r else 0) /
        ((Real.pi / 4) * groverHarmonicSqrtSum 512 / 32) := by
    rw [lt_div_iff₀ hden_pos]
    set H_ub : ℝ := (1 : ℝ) + 100000 / 141421 + 100000 / 173205 + 1 / 2 +
      2 * (2263847 / 100000 - 2121320 / 1000000)
    have h1 : (Real.pi / 4) * groverHarmonicSqrtSum 512 <
        ((3141593 / 1000000 : ℝ) / 4) * groverHarmonicSqrtSum 512 :=
      mul_lt_mul_of_pos_right (by linarith) hHpos
    have h2 : ((3141593 / 1000000 : ℝ) / 4) * groverHarmonicSqrtSum 512 ≤
        ((3141593 / 1000000 : ℝ) / 4) * H_ub :=
      mul_le_mul_of_nonneg_left hH_le (by norm_num)
    have hden_lt :
        (Real.pi / 4) * groverHarmonicSqrtSum 512 / 32 <
        ((3141593 / 1000000 : ℝ) / 4) * H_ub / 32 := by linarith
    have hrat :
        (26229 / 1000000 : ℝ) * (((3141593 / 1000000 : ℝ) / 4) * H_ub / 32) <
        (564181 : ℝ) / (2 * (10000000 : ℝ)) := by
      simp only [H_ub]; norm_num
    nlinarith [hden_lt, hrat, hnum_le]
  exact hstrict.trans_le (by simpa only [f, Nat.cast_ofNat] using hgen)

end GroverParallel
