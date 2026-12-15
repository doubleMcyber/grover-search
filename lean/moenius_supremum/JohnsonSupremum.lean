import FindAllGeneralFloor

/-!
# The supremum step of the finite-instance Find-All bridge

`GroverParallel.relCost_floor_general_johnson` gives, for every filler `F` with
`SolvesFindAll F` and every nonnegative weight sequence `c` whose dominant blocks
`(m, 0, b)` have quadratic-form norm at most one, the floor
`obj k c / norml m k ≤ F.relCost m k`.

This file takes the supremum over the limiting Johnson program.

* `AllFeasible m k c`: every block `(s, a, b)` with `1 ≤ s ≤ m`, `2a ≤ s`, `a + b ≤ k`
  (path length `min (s - 2a) (k - a - b)`, edge weights `c (a + b + t) * spinWeight (s - 2a) t`)
  has quadratic-form norm at most one. Signs of `c` are unrestricted.
* `DomFeasible m k c`: exactly the hypotheses of `relCost_floor_general_johnson`.
* `PJ m k` and `PJdom m k` are the suprema of `obj k` over the two feasible sets.

Main results: `relCost_floor_johnson_sup` (`PJ m k / norml m k ≤ F.relCost m k`),
`relCost_floor_johnson_sup_dom` (the same for `PJdom`), `PJ_le_PJdom`, and `PJ_pos`.
The sets are bounded above (`valAll_bdd`, `valDom_bdd`), so the suprema are genuine.
-/

noncomputable section

namespace JohnsonSupremum

open JointFindAllCore

/-- Limiting objective `L(c) = ∑_{r<k} c_r / (2 √(k - r))`. -/
def obj (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r))

/-- Normalisation `(π/4) H(k) / √m`, so `obj / norml` is a ratio against the vanilla cost. -/
def norml (m k : ℕ) : ℝ :=
  (Real.pi / 4) * QuantumComputation.Specs.groverHarmonicSqrtSum k / Real.sqrt (m : ℝ)

/-- Block `(s, a, b)` of the limiting Johnson program has quadratic-form norm at most one.
The path length is passed as `L` with a defining equation to avoid dependent rewriting. -/
def BlockOK (k : ℕ) (c : ℕ → ℝ) (s a b : ℕ) : Prop :=
  ∀ L : ℕ, L = min (s - 2 * a) (k - (a + b)) → ∀ z : Fin (L + 1) → ℝ,
    |tridiagQuad L (fun t => c (a + b + t) * spinWeight (s - 2 * a) t) z| ≤ sqNorm z

/-- Feasibility for all blocks, signed weights. -/
def AllFeasible (m k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ s a b : ℕ, 1 ≤ s → s ≤ m → 2 * a ≤ s → a + b ≤ k → BlockOK k c s a b

/-- The hypotheses of `GroverParallel.relCost_floor_general_johnson`. -/
def DomFeasible (m k : ℕ) (c : ℕ → ℝ) : Prop :=
  (∀ r < k, 0 ≤ c r) ∧
  ∀ b < k, ∀ z : Fin (min m (k - b) + 1) → ℝ,
    |tridiagQuad (min m (k - b)) (fun t => c (b + t) * spinWeight m t) z| ≤ sqNorm z

def valAll (m k : ℕ) : Set ℝ := {v | ∃ c, AllFeasible m k c ∧ obj k c = v}

def valDom (m k : ℕ) : Set ℝ := {v | ∃ c, DomFeasible m k c ∧ obj k c = v}

/-- Value of the limiting Johnson program over all blocks and signed weights. -/
def PJ (m k : ℕ) : ℝ := sSup (valAll m k)

/-- Value of the dominant-block program with nonnegative weights. -/
def PJdom (m k : ℕ) : ℝ := sSup (valDom m k)

/-! ### Sign gauge -/

theorem tridiagQuad_gauge (c w : ℕ → ℝ) (d L : ℕ) (x : Fin (L + 1) → ℝ) :
    tridiagQuad L (fun t => c (d + t) * w t) (gaugeVec c d L x) =
      tridiagQuad L (fun t => |c (d + t)| * w t) x := by
  unfold tridiagQuad gaugeVec
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  have he : gauge c (d + t.val) * gauge c (d + (t.val + 1)) * c (d + t.val) =
      |c (d + t.val)| := gauge_edge c (d + t.val)
  rw [← he]
  ring

theorem domFeasible_abs_of_all {m k : ℕ} {c : ℕ → ℝ} (hm : 1 ≤ m) (h : AllFeasible m k c) :
    DomFeasible m k (fun r => |c r|) := by
  refine ⟨fun r _ => abs_nonneg _, fun b hb z => ?_⟩
  have hblk := h m 0 b hm le_rfl (by omega) (by omega) (min m (k - b)) (by simp)
    (gaugeVec c b (min m (k - b)) z)
  rw [gaugeVec_sqNorm] at hblk
  have hfun : (fun t => c (0 + b + t) * spinWeight (m - 2 * 0) t) =
      fun t => c (b + t) * spinWeight m t := by
    funext t; simp
  rw [hfun, tridiagQuad_gauge] at hblk
  exact hblk

theorem obj_le_obj_abs (k : ℕ) (c : ℕ → ℝ) : obj k c ≤ obj k (fun r => |c r|) := by
  unfold obj
  refine Finset.sum_le_sum fun r _ => ?_
  exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)

/-! ### Boundedness -/

/-- Indicator of the first two vertices of a path. -/
def e01 (L : ℕ) : Fin (L + 1) → ℝ := fun i => if i.val ≤ 1 then 1 else 0

theorem quad_e01 (L : ℕ) (hL : 1 ≤ L) (y : ℕ → ℝ) : tridiagQuad L y (e01 L) = 2 * y 0 := by
  unfold tridiagQuad
  rw [Fintype.sum_eq_single (⟨0, hL⟩ : Fin L)]
  · simp [e01]
  · intro t ht
    have ht' : t.val ≠ 0 := fun h => ht (Fin.ext h)
    have h2 : ¬ (t.val + 1 ≤ 1) := by omega
    simp [e01, h2, ht']

theorem sqNorm_e01 (L : ℕ) (hL : 1 ≤ L) : sqNorm (e01 L) = 2 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hz : ∀ j : Fin L', e01 (L' + 1) j.succ.succ = 0 := by
    intro j
    unfold e01
    rw [if_neg]
    simp only [Fin.val_succ]
    omega
  unfold sqNorm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hz]
  simp [e01] <;> norm_num

theorem dom_coeff_le_one {m k : ℕ} {c : ℕ → ℝ} (hm : 1 ≤ m) (hd : DomFeasible m k c)
    {r : ℕ} (hr : r < k) : c r ≤ 1 := by
  have hL : 1 ≤ min m (k - r) := le_min hm (by omega)
  have h := hd.2 r hr (e01 (min m (k - r)))
  rw [quad_e01 _ hL, sqNorm_e01 _ hL] at h
  have hsw : 1 ≤ spinWeight m 0 := by
    unfold spinWeight
    have hx : (1 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) * ((m - 0 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      simpa using this
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hx
  have hc0 := hd.1 r hr
  have h2 := (abs_le.mp h).2
  simp only [add_zero] at h2
  nlinarith

/-- Crude explicit upper bound on the objective of a feasible point. -/
def bound (k : ℕ) : ℝ := ∑ r ∈ Finset.range k, 1 / (2 * Real.sqrt ((k : ℝ) - r))

theorem obj_le_bound_of_dom {m k : ℕ} {c : ℕ → ℝ} (hm : 1 ≤ m) (hd : DomFeasible m k c) :
    obj k c ≤ bound k := by
  unfold obj bound
  refine Finset.sum_le_sum fun r hr => ?_
  exact div_le_div_of_nonneg_right (dom_coeff_le_one hm hd (Finset.mem_range.mp hr))
    (by positivity)

theorem valDom_bdd {m k : ℕ} (hm : 1 ≤ m) : BddAbove (valDom m k) := by
  refine ⟨bound k, ?_⟩
  rintro v ⟨c, hc, rfl⟩
  exact obj_le_bound_of_dom hm hc

theorem valAll_bdd {m k : ℕ} (hm : 1 ≤ m) : BddAbove (valAll m k) := by
  refine ⟨bound k, ?_⟩
  rintro v ⟨c, hc, rfl⟩
  exact (obj_le_obj_abs k c).trans (obj_le_bound_of_dom hm (domFeasible_abs_of_all hm hc))

/-! ### Nonemptiness -/

theorem obj_zero (k : ℕ) : obj k (fun _ => 0) = 0 := by
  unfold obj
  simp

theorem zero_allFeasible (m k : ℕ) : AllFeasible m k (fun _ => 0) := by
  intro s a b _ _ _ _ L _ z
  unfold tridiagQuad sqNorm
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, abs_zero]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_domFeasible (m k : ℕ) : DomFeasible m k (fun _ => 0) := by
  refine ⟨fun _ _ => le_rfl, fun b _ z => ?_⟩
  unfold tridiagQuad sqNorm
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, abs_zero]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem valAll_nonempty (m k : ℕ) : (valAll m k).Nonempty :=
  ⟨0, fun _ => 0, zero_allFeasible m k, obj_zero k⟩

theorem valDom_nonempty (m k : ℕ) : (valDom m k).Nonempty :=
  ⟨0, fun _ => 0, zero_domFeasible m k, obj_zero k⟩

/-! ### Comparison of the two programs -/

theorem le_PJ {m k : ℕ} (hm : 1 ≤ m) {c : ℕ → ℝ} (hc : AllFeasible m k c) :
    obj k c ≤ PJ m k :=
  le_csSup (valAll_bdd hm) ⟨c, hc, rfl⟩

theorem le_PJdom {m k : ℕ} (hm : 1 ≤ m) {c : ℕ → ℝ} (hc : DomFeasible m k c) :
    obj k c ≤ PJdom m k :=
  le_csSup (valDom_bdd hm) ⟨c, hc, rfl⟩

theorem PJ_le_PJdom {m k : ℕ} (hm : 1 ≤ m) : PJ m k ≤ PJdom m k := by
  unfold PJ
  refine csSup_le (valAll_nonempty m k) ?_
  rintro v ⟨c, hc, rfl⟩
  exact (obj_le_obj_abs k c).trans (le_PJdom hm (domFeasible_abs_of_all hm hc))

/-! ### The floor -/

theorem norml_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 0 < norml m k := by
  have hH : 0 < QuantumComputation.Specs.groverHarmonicSqrtSum k := by
    unfold QuantumComputation.Specs.groverHarmonicSqrtSum
    apply Finset.sum_pos
    · intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have : (0 : ℝ) < r := by exact_mod_cast hr1
      positivity
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hk⟩⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  unfold norml
  positivity

theorem relCost_floor_dom (F : GroverParallel.FindAllFiller) (hF : GroverParallel.SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true)
    (c : ℕ → ℝ) (hc : DomFeasible m k c) :
    obj k c / norml m k ≤ (F.relCost m k : ℝ) :=
  GroverParallel.relCost_floor_general_johnson F hF m k hm hk hcell c hc.1 hc.2

/-- Floor for a single all-block feasible point with signed weights. -/
theorem relCost_floor_allBlock (F : GroverParallel.FindAllFiller)
    (hF : GroverParallel.SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true)
    (c : ℕ → ℝ) (hc : AllFeasible m k c) :
    obj k c / norml m k ≤ (F.relCost m k : ℝ) :=
  (div_le_div_of_nonneg_right (obj_le_obj_abs k c) (norml_pos hm hk).le).trans
    (relCost_floor_dom F hF m k hm hk hcell _ (domFeasible_abs_of_all hm hc))

/-- Supremum floor, dominant-block program. -/
theorem relCost_floor_johnson_sup_dom (F : GroverParallel.FindAllFiller)
    (hF : GroverParallel.SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true) :
    PJdom m k / norml m k ≤ (F.relCost m k : ℝ) := by
  have hn := norml_pos hm hk
  rw [div_le_iff₀ hn]
  unfold PJdom
  refine csSup_le (valDom_nonempty m k) ?_
  rintro v ⟨c, hc, rfl⟩
  exact (div_le_iff₀ hn).mp (relCost_floor_dom F hF m k hm hk hcell c hc)

/-- Theorem 13 (supremum form): every filler meeting `SolvesFindAll` at a claimed cell
`(m, k)` has relative cost at least `P_{m,k} / ((π/4) H(k) / √m)`, where `P_{m,k}` is the
value of the limiting Johnson program over all blocks and signed weights. -/
theorem relCost_floor_johnson_sup (F : GroverParallel.FindAllFiller)
    (hF : GroverParallel.SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true) :
    PJ m k / norml m k ≤ (F.relCost m k : ℝ) :=
  (div_le_div_of_nonneg_right (PJ_le_PJdom hm) (norml_pos hm hk).le).trans
    (relCost_floor_johnson_sup_dom F hF m k hm hk hcell)

/-! ### Positivity, so the floor is not vacuous and `PJ m k ≤ 0` is false -/

/-- Weight `1/√m` on the edge at level `0`, zero elsewhere. -/
def cOne (m : ℕ) : ℕ → ℝ := fun r => if r = 0 then 1 / Real.sqrt (m : ℝ) else 0

theorem cOne_allFeasible (m k : ℕ) (hm : 1 ≤ m) : AllFeasible m k (cOne m) := by
  intro s a b _ hsle _ _ L _ z
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hl2 : ∀ x : Fin (L + 1) → ℝ,
      sqNorm (tridiagApply L (fun t => cOne m (a + b + t) * spinWeight (s - 2 * a) t) x) ≤
      1 ^ 2 * sqNorm x := by
    intro x
    simpa using dimer_tridiag_l2_le_one L
      (fun t => cOne m (a + b + t) * spinWeight (s - 2 * a) t)
      (fun t => by
        have h1 : a + b + (t + 1) ≠ 0 := by omega
        simp [cOne, h1])
      (fun t => by
        show |cOne m (a + b + t) * spinWeight (s - 2 * a) t| ≤ 1
        unfold cOne
        split_ifs with h0
        · have ht : t = 0 := by omega
          subst ht
          have hsw : spinWeight (s - 2 * a) 0 ≤ Real.sqrt (m : ℝ) := by
            unfold spinWeight
            apply Real.sqrt_le_sqrt
            have : ((s - 2 * a - 0 : ℕ) : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast (by omega : s - 2 * a - 0 ≤ m)
            simpa using this
          rw [abs_of_nonneg (mul_nonneg (by positivity) (spinWeight_nonneg _ _))]
          rw [one_div_mul_eq_div, div_le_one hsm]
          exact hsw
        · simp) x
  simpa using GroverParallel.tridiagQuad_le_of_l2 L _ 1 (by norm_num) hl2 z

theorem PJ_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 0 < PJ m k := by
  have hle : obj k (cOne m) ≤ PJ m k := le_PJ hm (cOne_allFeasible m k hm)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnn : ∀ r ∈ Finset.range k, 0 ≤ cOne m r / (2 * Real.sqrt ((k : ℝ) - r)) := by
    intro r _
    unfold cOne
    split_ifs <;> positivity
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hterm : cOne m 0 / (2 * Real.sqrt ((k : ℝ) - ((0 : ℕ) : ℝ))) =
      1 / Real.sqrt (m : ℝ) / (2 * Real.sqrt (k : ℝ)) := by
    simp [cOne]
  have hpos : 0 < obj k (cOne m) := by
    unfold obj
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn h0)
    show 0 < cOne m 0 / (2 * Real.sqrt ((k : ℝ) - ((0 : ℕ) : ℝ)))
    rw [hterm]
    positivity
  exact lt_of_lt_of_le hpos hle

theorem not_PJ_nonpos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : ¬ PJ m k ≤ 0 :=
  not_le.mpr (PJ_pos hm hk)

end JohnsonSupremum

end
