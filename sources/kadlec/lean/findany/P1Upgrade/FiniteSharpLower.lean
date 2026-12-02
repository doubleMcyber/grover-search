import Track2Grover.CoupledHistory
import Track2Grover.LowerPotential
import Track2Grover.CoupledPathBridge
import Track2Grover.CoupledLimit
import Track2Grover.LowerActual
import Track2Grover.FirstQuery
import Track2Grover.DenseFindAny
import Track2Grover.FiniteReduction

/-!
# P1-05: Machine-Checked Finite-`n` Sharpenings (Remark 3.3 Elevated to Tier A)

Formalizes both finite-`n` sharpenings of the parallel `GroverFindAny` lower bound from Paper 1
Remark 3.3 into Tier A Lean 4.35.0 theorems (without modifying any archived `Track2Grover` files):

1. **Tighter numerator `(c - f(k / N))` (`actual_expected_rounds_sharp`, `finite_sharp`):**
   - Proves `profile_antitone` on `[0, π / 2]` and `potential_le_profile_arccos_sqrt`.
   - Proves `tree_accounting_sharp` and `completion_le_queries_sharp`.
   - Establishes for ALL `0 < m`, `0 < k`, `k ≤ 2 ^ n`:
     `ENNReal.ofReal (((π / 4 + 1 / 2) - Lower.profile (arccos (√((k : ℝ) / (2 : ℝ) ^ n)))) / (2 * arcsin (√((m : ℝ) * k / (2 : ℝ) ^ n)))) ≤ Actual.mean C k σ`
     (and the corresponding `AvgOracleCostBound` bound `finite_sharp`), together with the clean
     `2 * k ≤ 2 ^ n` simplification (`actual_expected_rounds_half`, `finite_half`) where the
     numerator equals `(π / 4 + 1 / 2) - (k : ℝ) / (2 : ℝ) ^ n`.
2. **Unconditional one-round floor (`one_le_expected_rounds_pointwise`, `one_le_mean_expected_rounds`,
   `one_le_finite_avg_bound`, and combined `max 1 ...` theorems):**
   - Proves `cut_below`: aborting at the first oracle is operationally below the compiled circuit.
   - Proves that for `k < 2 ^ n`, probability-one correctness across all `S ∈ groverTargetSets n k`
     forces the zero-query aborted output trace to vanish identically (`cut_trace_eq_zero`).
   - Deduces **pointwise** `1 ≤ expectedCost ... (program C S) (seed w σ)` for EVERY target set
     `S ∈ groverTargetSets n k`, hence `1 ≤ Actual.mean C k σ`, `1 ≤ q` for `AvgOracleCostBound`,
     and the combined `max 1 (sharpBound n m k)` lower bounds.
-/

namespace P1Upgrade.FiniteSharpLower

open Real Filter Operator ResourceCounting QuantumComputation.Specs Finset QProg
open Track2Grover Track2Grover.Lower Track2Grover.CoupledHistory Track2Grover.CoupledActions
open Track2Grover.CoupledLabels Track2Grover.CoupledPathBridge Track2Grover.Path
open scoped BigOperators RealInnerProductSpace Topology NNReal ENNReal

/-! ## Part 1: Tighter Numerator `c - profile (arccos (√(k / 2 ^ n)))` -/

private lemma cos_pi_div_four_sq : cos (π / 4) ^ 2 = 1 / 2 := by
  rw [cos_pi_div_four]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `Lower.profile` is antitone on `[0, π / 2]`. -/
theorem profile_antitone : AntitoneOn Lower.profile (Set.Icc 0 (π / 2)) := by
  intro a ha b hb hab
  unfold Lower.profile
  split_ifs with hb4 ha4 ha4
  · linarith
  · linarith
  · have hcos_nonneg : 0 ≤ cos b :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, pi_pos], hb.2⟩
    have hcos_le : cos b ≤ cos (π / 4) :=
      cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hb.2, pi_pos]) (le_of_not_ge hb4)
    have hsq : cos b ^ 2 ≤ 1 / 2 := by
      rw [← cos_pi_div_four_sq]
      exact pow_le_pow_left₀ hcos_nonneg hcos_le 2
    unfold Lower.c
    linarith
  · have hcos_nonneg : 0 ≤ cos b :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, pi_pos], hb.2⟩
    have hcos_le : cos b ≤ cos a :=
      cos_le_cos_of_nonneg_of_le_pi ha.1 (by linarith [hb.2, pi_pos]) hab
    exact pow_le_pow_left₀ hcos_nonneg hcos_le 2

/-- For `u ∈ [0, 1 / 2]`, `Lower.profile (arccos (√u)) = u`. -/
theorem profile_arccos_sqrt_eq_self {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Lower.profile (arccos (√u)) = u := by
  have hcos_pos : 0 ≤ cos (π / 4) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsqrt_le : √u ≤ cos (π / 4) := by
    apply (Real.sqrt_le_left hcos_pos).mpr
    rw [cos_pi_div_four_sq]
    exact hu1
  have hsqrt_le_one : √u ≤ 1 := hsqrt_le.trans (cos_le_one _)
  have hpi4_le : π / 4 ≤ arccos (√u) := by
    rw [← arccos_cos (by positivity : (0 : ℝ) ≤ π / 4) (by linarith [pi_pos] : π / 4 ≤ π)]
    exact arccos_le_arccos hsqrt_le
  have hcos_eq : cos (arccos (√u)) ^ 2 = u := by
    rw [cos_arccos (by linarith [sqrt_nonneg u]) hsqrt_le_one, sq_sqrt hu0]
  unfold Lower.profile
  split_ifs with hle
  · have heq : arccos (√u) = π / 4 := le_antisymm hle hpi4_le
    have hu_half : u = 1 / 2 := by
      rw [← hcos_eq, heq, cos_pi_div_four_sq]
    unfold Lower.c
    linarith
  · exact hcos_eq

/-- On `[0, π / 2]`, `Lower.profile a ≤ Lower.c * cos a ^ 2`. -/
theorem profile_le_c_mul_cos_sq {a : ℝ} (ha : a ∈ Set.Icc 0 (π / 2)) :
    Lower.profile a ≤ Lower.c * cos a ^ 2 := by
  have hs := Lower.stopping_loss (s := 1) (r := 0) (by norm_num) le_rfl ha.1 ha.2
    (b := 0) le_rfl (by positivity)
    (by simp; positivity)
    (by simp only [zero_mul, one_mul]; nlinarith [sin_sq_add_cos_sq a, sq_nonneg (sin a)])
  simpa using hs

/-- Sharp halted-branch potential bound: if `‖K.starProjection x‖ ^ 2 ≤ p * ‖x‖ ^ 2` with
`p ∈ [0, 1]`, then `potential K x ≤ Lower.profile (arccos (√p)) * ‖x‖ ^ 2`. -/
theorem potential_le_profile_arccos_sqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) {x : E}
    (support : ‖K.starProjection x‖ ^ 2 ≤ p * ‖x‖ ^ 2) :
    CoupledHistory.potential K x ≤ Lower.profile (arccos (√p)) * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [CoupledHistory.potential, hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hratio_sq : (‖K.starProjection x‖ / ‖x‖) ^ 2 ≤ p := by
    rw [div_pow, div_le_iff₀ (pow_pos hxpos 2)]
    exact support
  have hratio_le : ‖K.starProjection x‖ / ‖x‖ ≤ √p := le_sqrt_of_sq_le hratio_sq
  have hangle_le : arccos (√p) ≤ QueryAngle.alpha K x := arccos_le_arccos hratio_le
  have hp_mem : arccos (√p) ∈ Set.Icc 0 (π / 2) :=
    ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (sqrt_nonneg p)⟩
  have hprof : Lower.profile (QueryAngle.alpha K x) ≤ Lower.profile (arccos (√p)) :=
    profile_antitone hp_mem (CoupledHistory.angle_range K x) hangle_le
  unfold CoupledHistory.potential
  rw [mul_comm (Lower.profile (arccos (√p)))]
  exact mul_le_mul_of_nonneg_left hprof (sq_nonneg ‖x‖)

/-- Sharp tree accounting replacing the coarse halted-branch charge `c * p * h` with
`Lower.profile (arccos (√p)) * h`. -/
theorem tree_accounting_sharp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {p v t h f : ℝ} (hp : p ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 π)
    {x : E} (tree : CoupledHistory.Run K p v x t h f) :
    h + f = ‖x‖ ^ 2 ∧
      CoupledHistory.potential K x ≤ v * t + Lower.profile (arccos (√p)) * h + Lower.c * f := by
  induction tree with
  | done x support =>
    refine ⟨by ring, ?_⟩
    have hpot := potential_le_profile_arccos_sqrt K hp.1 hp.2 support
    linarith
  | cutoff x =>
    refine ⟨by ring, ?_⟩
    have ap := CoupledHistory.angle_range K x
    have hprof : Lower.profile (QueryAngle.alpha K x) ≤ Lower.c := by
      unfold Lower.profile
      split_ifs
      · linarith [ap.1]
      · unfold Lower.c
        nlinarith [two_le_pi, sin_sq_add_cos_sq (QueryAngle.alpha K x),
          sq_nonneg (sin (QueryAngle.alpha K x))]
    dsimp [CoupledHistory.potential]
    nlinarith only [mul_le_mul_of_nonneg_left hprof (sq_nonneg ‖x‖)]
  | query x O hinv hcomp next ih =>
    have hq := Lower.query_loss (sq_nonneg ‖x‖)
      (show |QueryAngle.alpha K x - QueryAngle.alpha K (O x)| ≤ v by
        rw [abs_sub_comm]
        exact QueryAngle.one_query K O hinv hv.1 hv.2 hcomp x)
    simp only [CoupledHistory.potential, O.norm_map] at ih ⊢
    exact ⟨ih.1, by linarith [ih.2]⟩
  | instrument x M complete commute branches ih =>
    refine ⟨?_, ?_⟩
    · rw [← sum_add_distrib]
      simpa only [fun j ↦ (ih j).1] using complete x
    have hpar : ∑ j, ‖M j x‖ ^ 2 * cos (QueryAngle.alpha K (M j x)) ^ 2 =
        ‖x‖ ^ 2 * cos (QueryAngle.alpha K x) ^ 2 := by
      simp_rw [CoupledHistory.projection_energy, commute]
      exact complete _
    have hs := CoupledHistory.split_potential (CoupledHistory.angle_range K x)
      (fun j ↦ CoupledHistory.angle_range K (M j x))
      (fun j ↦ sq_nonneg ‖M j x‖) (complete x) hpar
    apply hs.trans
    simpa only [CoupledHistory.potential, sum_add_distrib, ← mul_sum] using
      sum_le_sum (s := univ) (fun j _ ↦ (ih j).2)

/-- Sharp completion-vs-queries inequality for a finite execution tree started in a common unit
workspace state. -/
theorem completion_le_queries_sharp {n m k q : ℕ} [Nonempty (Labels n k)]
    (hkN : k ≤ 2 ^ n) {b : ℝ} (_hb : b ∈ Set.Icc 0 1)
    (T : Trees n m q) (u : Space q) (hu : ‖u‖ = 1)
    (tree : Run (uniform (Labels n k) (Space q)) (k / (2 : ℝ) ^ n) (2 * arcsin (√b))
      (copy (Labels n k) (Space q) u)
      (paid T (copy (Labels n k) _ u))
      (finished T (copy (Labels n k) _ u))
      (unfinished T (copy (Labels n k) _ u))) :
    (Lower.c - Lower.profile (arccos (√((k : ℝ) / (2 : ℝ) ^ n)))) *
      finished T (copy (Labels n k) _ u) ≤
      (2 * arcsin (√b)) * paid T (copy (Labels n k) _ u) := by
  let x := copy (Labels n k) (Space q) u
  have hx : x ∈ uniform (Labels n k) (Space q) := fun _ _ ↦ rfl
  have hx2 : ‖x‖ ^ 2 = Fintype.card (Labels n k) := by
    rw [sum_energy]
    change (∑ _ : Labels n k, ‖u‖ ^ 2) = _
    simp [hu]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hx2
    have : (0 : ℝ) < Fintype.card (Labels n k) := by positivity
    linarith
  have ha : QueryAngle.alpha (uniform (Labels n k) (Space q)) x = 0 := by
    simp [QueryAngle.alpha, Submodule.starProjection_eq_self_iff.mpr hx, norm_ne_zero_iff.mpr hx0]
  have hp_mem : ((k : ℝ) / (2 : ℝ) ^ n) ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hkN)⟩
  have hh := tree_accounting_sharp _ hp_mem
    ⟨mul_nonneg (by norm_num) (arcsin_nonneg.mpr (sqrt_nonneg b)),
      by linarith [arcsin_le_pi_div_two (√b)]⟩ tree
  change finished T x + unfinished T x = ‖x‖ ^ 2 ∧ potential _ x ≤ _ at hh
  obtain ⟨hs, hp⟩ := hh
  rw [potential, ha, Lower.profile, ite_eq_left (by positivity : (0 : ℝ) ≤ π / 4), sub_zero] at hp
  change (Lower.c - Lower.profile (arccos (√((k : ℝ) / (2 : ℝ) ^ n)))) * finished T x ≤ _
  rw [← hs] at hp
  linarith

/-- Sharp finite-`n` lower bound with tighter numerator `c - profile (arccos (√(k / 2 ^ n)))`. -/
noncomputable def sharpBound (n m k : ℕ) : ℝ :=
  ((π / 4 + 1 / 2) - Lower.profile (arccos (√((k : ℝ) / (2 : ℝ) ^ n)))) /
    (2 * arcsin (√((m : ℝ) * k / (2 : ℝ) ^ n)))

/-- `sharpBound` is always at least the archived `Lower.finiteBound`. -/
theorem finiteBound_le_sharpBound {n m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hkN : k ≤ 2 ^ n) :
    Lower.finiteBound n m k ≤ sharpBound n m k := by
  have hv : 0 < 2 * arcsin (√((m : ℝ) * k / (2 : ℝ) ^ n)) :=
    mul_pos (by norm_num) (arcsin_pos.mpr (by positivity))
  unfold Lower.finiteBound sharpBound
  apply div_le_div_of_nonneg_right _ hv.le
  have hη0 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
  have hη1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hkN)
  have hsqrt1 : √((k : ℝ) / (2 : ℝ) ^ n) ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hmem : arccos (√((k : ℝ) / (2 : ℝ) ^ n)) ∈ Set.Icc 0 (π / 2) :=
    ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (sqrt_nonneg _)⟩
  have hle := profile_le_c_mul_cos_sq hmem
  rw [cos_arccos (by linarith [sqrt_nonneg ((k : ℝ) / (2 : ℝ) ^ n)]) hsqrt1, sq_sqrt hη0] at hle
  unfold Lower.c at hle ⊢
  linarith

/-- Whenever `2 * k ≤ 2 ^ n`, `sharpBound` simplifies cleanly to
`((π / 4 + 1 / 2) - k / 2 ^ n) / (2 * arcsin (√(m * k / 2 ^ n)))`. -/
theorem sharpBound_eq_half {n m k : ℕ} (hkN2 : 2 * k ≤ 2 ^ n) :
    sharpBound n m k =
      ((π / 4 + 1 / 2) - (k : ℝ) / (2 : ℝ) ^ n) /
        (2 * arcsin (√((m : ℝ) * k / (2 : ℝ) ^ n))) := by
  have hhalf : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h : (2 : ℝ) * k ≤ (2 : ℝ) ^ n := by exact_mod_cast hkN2
    linarith
  simp only [sharpBound, profile_arccos_sqrt_eq_self (by positivity) hhalf]

private theorem score_nonneg_local {V : Type} {q h : ℕ} (O : Unitary (2 ^ h)) (a : ℝ)
    (ha : 0 ≤ a) (P : Vec q → ℝ) (Q : Store V → Vec q → ℝ)
    (hP : ∀ u, 0 ≤ P u) (hQ : ∀ σ u, 0 ≤ Q σ u) (T : Tree V q h) (u) :
    0 ≤ score O a P Q T u := by
  induction T generalizing u with
  | timeout => exact hP _
  | halt σ => exact hQ _ _
  | fixed _ _ ih => exact ih _
  | query _ _ ih =>
    exact add_nonneg (mul_nonneg ha (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)) (ih _)
  | measure _ _ ih => exact sum_nonneg fun i _ ↦ ih i _

/-- Passage from finite truncated trees to nested loops with the sharp numerator. -/
theorem of_seed_semantics_sharp {n m k q : ℕ} {C : Circuit n m q} {bound : ℝ}
    (hk : 0 < k) (hkN : k ≤ 2 ^ n) (σ : Store Grover.Var)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hangle : arcsin (√b) = arcsin (√((m : ℝ) * k / 2 ^ n)))
    (cor : Correct C k)
    (cost : ∃ z : Finset (Fin (2 ^ n)) → ℝ≥0,
      (∀ S ∈ groverTargetSets n k, expectedCost (CostModel.ofEmbeddedOracle
        (groverParallelMarkingOracle m S)) (Lower.program C S) (seed q σ) ≤ (z S : ℝ≥0∞)) ∧
      (∑ S ∈ groverTargetSets n k, (z S : ℝ)) / (groverTargetSets n k).card ≤ bound)
    (inv : ∀ (r : QRegister ((n + 1) * m) q) (S : Labels n k),
      Function.Involutive (act (r.embedUnitary (groverParallelMarkingOracle m S.1))))
    (compression : ∀ (r : QRegister ((n + 1) * m) q) (y : Space q),
      (1 - 2 * b) * (Fintype.card (Labels n k) : ℝ) * ‖y‖ ^ 2 ≤
        ∑ S : Labels n k, ⟪y, act (r.embedUnitary (groverParallelMarkingOracle m S.1)) y⟫)
    (prob : ∀ (O : Unitary (2 ^ ((n + 1) * m))) (F : Finite Grover.Var q ((n + 1) * m))
      (σ : Store Grover.Var) (g : Store Grover.Var → Prop) [DecidablePred g],
      ENNReal.ofReal (score O 0 (fun _ ↦ 0) (fun τ ψ ↦ if g τ then energy ψ else 0)
        (build F σ Tree.halt) (basisState 0)) =
        Fuel.obs (Path.compile O F) (seed q σ) (fun τ ↦ ⌜g τ⌝))
    (price : ∀ (O : Unitary (2 ^ ((n + 1) * m))) (F : Finite Grover.Var q ((n + 1) * m))
      (σ : Store Grover.Var),
      ENNReal.ofReal (score O 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (build F σ Tree.halt) (basisState 0)) ≤
        expectedCost (CostModel.ofEmbeddedOracle O) (Path.compile O F) (seed q σ)) :
    sharpBound n m k ≤ bound := by
  classical
  let L := Labels n k
  have hcard : 0 < (groverTargetSets n k).card := Finset.card_pos.mpr (by
    apply Finset.powersetCard_nonempty_of_le
    simpa using hkN)
  have : Nonempty (Labels n k) := by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard
    exact ⟨⟨s, hs⟩⟩
  have hb : b ∈ Set.Icc 0 1 := ⟨hb0.le, hb1⟩
  let v := 2 * arcsin (√b)
  have hv : 0 < v := mul_pos (by norm_num) (arcsin_pos.mpr (sqrt_pos.mpr hb0))
  let O (S : L) := groverParallelMarkingOracle m S.val
  let P (S : L) := C.compile QProg.qAssign (O S)
  let δ := seed q σ
  let T (i : ℕ) := build (Path.cut i C) σ Tree.halt
  let u : Space q := WithLp.toLp 2 (basisState 0)
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    simp [u]
  let x := copy (Labels n k) (Space q) u
  let out (S : L) := (interp (P S)).toStateFun δ
  have mout (S : L) : out S = (interp (Lower.program C S.val)).toStateFun δ := by
    simp [Lower.program, P, O, out, δ, seed_reset]
  have full (S : L) := correct_output_mass cor S.property δ
  have hbad i (S : Labels n k) : bad (T i) S (x S) = 0 := by
    let g (τ : Store Grover.Var) := ¬ OutputAverage.good S.val τ
    have h := prob (O S) (Path.cut i C) σ g
    rw [compile_cut] at h
    have hh := (Fuel.cofinal (P S)).upper i δ (fun τ ↦ ⌜g τ⌝)
    have hz : Fuel.obs (P S) δ (fun τ ↦ ⌜g τ⌝) = 0 := by
      rw [Fuel.obs, FirstQuery.mass_wp]
      change ENNReal.ofReal (expect (out S) (fun τ ↦ ⌜g τ⌝)) = _
      rw [expect_ofProp, mout]
      change ENNReal.ofReal (((((interp (Lower.program C S.val)).toStateFun δ).restrict
        (fun τ ↦ ¬ witnessStore S.val τ)).trace : ℝ)) = 0
      simp [(full S).2]
    have hz' := le_antisymm (h.le.trans (hh.trans hz.le)) bot_le
    have he (τ) (ψ : Vec q) : (if g τ then energy ψ else 0) =
        (if OutputAverage.good S.val τ then 0 else energy ψ) := by
      by_cases j : OutputAverage.good S.val τ <;> simp [g, j]
    simp_rw [he] at hz'
    apply le_antisymm (ENNReal.ofReal_eq_zero.mp hz')
    exact score_nonneg_local _ _ le_rfl _ _ (by simp)
      (fun τ ψ ↦ by split_ifs <;> first | rfl | exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) _ _
  let one (S : L) (i : ℕ) := score (O S) 0 (fun _ ↦ 0) (fun _ ↦ energy) (T i) (basisState 0)
  have hone (S : L) : Tendsto (one S) atTop (𝓝 1) := by
    let g (_ : Store Grover.Var) := True
    have hfull : Fuel.obs (P S) δ (fun τ ↦ ⌜g τ⌝) = 1 := by
      rw [Fuel.obs, FirstQuery.mass_wp]
      have htop : (fun τ : Store Grover.Var ↦ ⌜g τ⌝ : CQAssertion (Store Grover.Var) (2 ^ q)) = ⊤ := by
        ext τ; simp [g]
      rw [htop, FirstQuery.mass, expect_top]
      change ENNReal.ofReal ((out S).trace : ℝ) = _
      rw [mout, (full S).1]; simp [δ, seed_trace]
    have hlim := (Fuel.cofinal (P S)).limit δ (fun τ ↦ ⌜g τ⌝)
    rw [hfull] at hlim
    have he i : ENNReal.ofReal (one S i) = Fuel.obs (Fuel.cap i (P S)) δ (fun τ ↦ ⌜g τ⌝) := by
      simpa only [one, T, g, ite_true, compile_cut] using prob (O S) (Path.cut i C) σ g
    have hn i : 0 ≤ one S i := score_nonneg_local _ _ le_rfl _ _ (by simp)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) _ _
    have hlim' := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp hlim
    simpa only [Function.comp_def, ← he, ENNReal.toReal_ofReal (hn _), ENNReal.toReal_one] using hlim'
  have fsum : Tendsto (fun i ↦ finished (T i) x) atTop (𝓝 (Fintype.card L : ℝ)) := by
    change Tendsto (fun i ↦ ∑ S : L, one S i) atTop _
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using
      (tendsto_finsetSum univ (fun (S : L) _ ↦ hone S))
  obtain ⟨z, hz, hzmean⟩ := cost
  have hcost i : paid (T i) x ≤ (Fintype.card L : ℝ) * bound := by
    have hsum (S : L) : score (O S) 1 (fun _ ↦ 0) (fun _ _ ↦ 0) (T i) (basisState 0) ≤ (z S.val : ℝ) := by
      have h := price (O S) (Path.cut i C) σ
      rw [compile_cut] at h
      have hc := hz S.val S.property
      simp only [Lower.program, expectedCost_qSeq, expectedCost_qSet, CostModel.ofEmbeddedOracle,
        Nat.cast_zero, mul_zero, zero_add, seed_trace, ENNReal.coe_one, interp_qSet,
        QMonad.Q.toStateFun_qSet, seed_reset] at hc
      have hbnd := (h.trans (Fuel.cap_cost _ _ _ _)).trans hc
      change ENNReal.ofReal (score (O S) 1 (fun _ ↦ 0) (fun _ _ ↦ 0)
        (T i) (basisState 0)) ≤ (z S.val : ℝ≥0∞) at hbnd
      have hnon := score_nonneg_local (O S) 1 (by norm_num) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (by simp) (by simp) (T i) (basisState 0)
      simpa only [ENNReal.toReal_ofReal hnon, ENNReal.coe_toReal] using
        ENNReal.toReal_mono ENNReal.coe_ne_top hbnd
    apply (sum_le_sum (s := univ) (fun S _ ↦ hsum S)).trans
    rw [Finset.sum_coe_sort (groverTargetSets n k) (fun a ↦ (z a : ℝ)), Fintype.card_coe, mul_comm]
    exact (div_le_iff₀ (by exact_mod_cast hcard)).mp hzmean
  have hfin i := completion_le_queries_sharp hkN hb (T i) u hu
    (run_of_path hk b hb (fun r S ↦ inv r S) compression (T i) x (hbad i))
  have hcpos : (0 : ℝ) < Fintype.card L := by positivity
  have hl : (Lower.c - Lower.profile (arccos (√((k : ℝ) / (2 : ℝ) ^ n)))) * (Fintype.card L) ≤
      v * ((Fintype.card L : ℝ) * bound) := by
    apply le_of_tendsto (fsum.const_mul (Lower.c - Lower.profile (arccos (√((k : ℝ) / (2 : ℝ) ^ n)))))
    exact Eventually.of_forall fun i ↦ (hfin i).trans (mul_le_mul_of_nonneg_left (hcost i) hv.le)
  unfold sharpBound
  rw [← hangle]
  apply (div_le_iff₀ hv).mpr
  unfold Lower.c at hl
  exact le_of_mul_le_mul_right (by nlinarith only [hl]) hcpos

/-- Sharp finite-`n` extended-real lower bound on the actual uniform-average expected oracle
rounds for ALL `0 < m`, `0 < k`, `k ≤ 2 ^ n`. -/
theorem actual_expected_rounds_sharp {n m w k : ℕ} {C : Circuit n m w}
    (hm : 0 < m) (hk : 0 < k) (hkN : k ≤ 2 ^ n) (cor : Correct C k) (σ : Store Grover.Var) :
    ENNReal.ofReal (sharpBound n m k) ≤ Actual.mean C k σ := by
  classical
  let L := groverTargetSets n k
  let e (S : Finset (Fin (2 ^ n))) := expectedCost (CostModel.ofEmbeddedOracle
    (groverParallelMarkingOracle m S)) (Lower.program C S) (seed w σ)
  change ENNReal.ofReal (sharpBound n m k) ≤ (∑ S ∈ L, e S) / L.card
  by_cases hi : ∑ S ∈ L, e S = ∞
  · rw [hi, ENNReal.top_div_of_ne_top (by finiteness)]
    exact le_top
  have hcard : 0 < L.card := Finset.card_pos.mpr (by
    apply Finset.powersetCard_nonempty_of_le
    simpa using hkN)
  have he (S) (hS : S ∈ L) : e S ≠ ∞ := ENNReal.sum_ne_top.mp hi S hS
  let p : ℝ := (m : ℝ) * k / 2 ^ n
  let b := min p 1
  have hp : 0 < p := by unfold p; positivity
  have hangle : arcsin (√b) = arcsin (√p) := by
    by_cases h : p ≤ 1
    · simp [b, h]
    · have hs : 1 ≤ √p := Real.one_le_sqrt.mpr (le_of_not_ge h)
      simp [b, min_eq_right (le_of_not_ge h), arcsin_of_one_le hs]
  apply (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mpr
  rw [ENNReal.toReal_div, ENNReal.toReal_sum he]
  apply of_seed_semantics_sharp hk hkN σ b (lt_min hp (by norm_num))
    (min_le_right ..) hangle cor
  · refine ⟨fun S ↦ (e S).toNNReal, fun S hS ↦ ?_, ?_⟩
    · rw [ENNReal.coe_toNNReal (he S hS)]
    · simp [L, ENNReal.coe_toNNReal_eq_toReal]
  · exact fun r S ↦ Physical.act_involution r S.1
  · intro r y
    by_cases h : p ≤ 1
    · simpa [b, min_eq_left h, p] using Physical.compressed hk r y
    · rw [show b = 1 from min_eq_right (le_of_not_ge h)]
      have hterm (S : Labels n k) : -(‖y‖ ^ 2) ≤ ⟪y, act
          (r.embedUnitary (groverParallelMarkingOracle m S.1)) y⟫ := by
        have hh := real_inner_le_norm (-y)
          (act (r.embedUnitary (groverParallelMarkingOracle m S.1)) y)
        rw [inner_neg_left, norm_neg, LinearIsometry.norm_map] at hh
        nlinarith
      rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num]
      simpa [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun S _ ↦ hterm S)
  · exact fun O F τ g _ ↦ score_prob O F τ g
  · exact fun O F τ ↦ score_calls_le_cost O F τ

/-- Corollary when `2 * k ≤ 2 ^ n`: the sharp numerator simplifies cleanly to
`(π / 4 + 1 / 2) - k / 2 ^ n`. -/
theorem actual_expected_rounds_half {n m w k : ℕ} {C : Circuit n m w}
    (hm : 0 < m) (hk : 0 < k) (hkN2 : 2 * k ≤ 2 ^ n) (cor : Correct C k)
    (σ : Store Grover.Var) :
    ENNReal.ofReal (((π / 4 + 1 / 2) - (k : ℝ) / (2 : ℝ) ^ n) /
      (2 * arcsin (√((m : ℝ) * k / (2 : ℝ) ^ n)))) ≤ Actual.mean C k σ := by
  rw [← sharpBound_eq_half hkN2]
  exact actual_expected_rounds_sharp hm hk (by omega) cor σ

/-- Sharp finite-`n` lower bound for any `AvgOracleCostBound` certificate `q`. -/
theorem finite_sharp {n m w k : ℕ} {C : Circuit n m w} {q : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hkN : k ≤ 2 ^ n)
    (cor : Correct C k) (cost : AvgBound C k q) :
    sharpBound n m k ≤ q := by
  let σ : Store Grover.Var := fun _ ↦ 0
  obtain ⟨z, hz, hq⟩ := cost
  have hmean := actual_expected_rounds_sharp hm hk hkN cor σ
  have hcard : 0 < (groverTargetSets n k).card := Finset.card_pos.mpr (by
    apply Finset.powersetCard_nonempty_of_le
    simpa using hkN)
  have hle_sum : ∑ S ∈ groverTargetSets n k,
      expectedCost (CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (Lower.program C S) (seed w σ) ≤
      ∑ S ∈ groverTargetSets n k, (z S : ℝ≥0∞) :=
    Finset.sum_le_sum fun S hS ↦ by simpa [seed_trace] using hz S hS (seed w σ)
  have hle_mean : Actual.mean C k σ ≤
      (∑ S ∈ groverTargetSets n k, (z S : ℝ≥0∞)) / (groverTargetSets n k).card :=
    ENNReal.div_le_div_right hle_sum _
  have hfin : ENNReal.ofReal (sharpBound n m k) ≤
      (∑ S ∈ groverTargetSets n k, (z S : ℝ≥0∞)) / (groverTargetSets n k).card :=
    hmean.trans hle_mean
  have hne : (∑ S ∈ groverTargetSets n k, (z S : ℝ≥0∞)) / (groverTargetSets n k).card ≠ ⊤ := by
    apply ENNReal.div_ne_top
    · exact (ENNReal.sum_ne_top.mpr fun S _ ↦ ENNReal.coe_ne_top)
    · exact Nat.cast_ne_zero.mpr hcard.ne'
  have htoReal := (ENNReal.ofReal_le_iff_le_toReal hne).mp hfin
  rw [ENNReal.toReal_div, ENNReal.toReal_sum (fun S _ ↦ ENNReal.coe_ne_top)] at htoReal
  simp only [ENNReal.coe_toReal, ENNReal.toReal_natCast] at htoReal
  exact htoReal.trans hq

/-- Corollary for `AvgOracleCostBound` when `2 * k ≤ 2 ^ n`. -/
theorem finite_half {n m w k : ℕ} {C : Circuit n m w} {q : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hkN2 : 2 * k ≤ 2 ^ n)
    (cor : Correct C k) (cost : AvgBound C k q) :
    ((π / 4 + 1 / 2) - (k : ℝ) / (2 : ℝ) ^ n) /
      (2 * arcsin (√((m : ℝ) * k / (2 : ℝ) ^ n))) ≤ q := by
  rw [← sharpBound_eq_half hkN2]
  exact finite_sharp hm hk (by omega) cor cost

/-! ## Part 2: Unconditional One-Round Floor (`E[T] ≥ 1` for `0 < k < 2 ^ n`) -/

/-- Aborting at the first oracle call is operationally below the compiled circuit on every effect
and every initial state. -/
theorem cut_below {V : Type} [DecidableEq V] {q h : ℕ} (O : Unitary (2 ^ h))
    (C : FirstQuery.Circ V q h) (Δ : CQState (Store V) (2 ^ q))
    (θ : CQAssertion (Store V) (2 ^ q)) :
    FirstQuery.mass Δ (wp (FirstQuery.cut C) θ) ≤
      FirstQuery.mass Δ (wp (C.compile QProg.qAssign O) θ) := by
  induction C generalizing Δ θ with
  | skip => exact le_rfl
  | step => exact le_rfl
  | measure => exact le_rfl
  | oracle _ =>
    simp [FirstQuery.cut, FirstQuery.mass]
  | seq C D ihC ihD =>
    simp only [FirstQuery.cut, OracleDynamicCircuit.compile, wp_qSeq]
    refine (ihC Δ (wp (FirstQuery.cut D) θ)).trans ?_
    rw [FirstQuery.mass_wp (C.compile QProg.qAssign O),
        FirstQuery.mass_wp (C.compile QProg.qAssign O)]
    exact ihD _ θ
  | qIf g C D ihC ihD =>
    simp only [FirstQuery.cut, OracleDynamicCircuit.compile, wp_qIf, FirstQuery.mass_ite]
    exact add_le_add (ihC _ _) (ihD _ _)
  | qWhile g C ih =>
    simp only [FirstQuery.cut, OracleDynamicCircuit.compile]
    have hfin (t : ℕ) (δ : CQState (Store V) (2 ^ q)) (φ : CQAssertion (Store V) (2 ^ q)) :
        FirstQuery.mass δ (whileRecWP (wp (FirstQuery.cut C)) g t φ) ≤
          FirstQuery.mass δ (whileRecWP (wp (C.compile QProg.qAssign O)) g t φ) := by
      induction t generalizing δ with
      | zero => simp [whileRecWP, FirstQuery.mass]
      | succ t iht =>
        simp only [whileRecWP, FirstQuery.mass_ite]
        refine add_le_add ?_ le_rfl
        refine (ih (δ.restrict g) (whileRecWP (wp (FirstQuery.cut C)) g t φ)).trans ?_
        rw [FirstQuery.mass_wp (C.compile QProg.qAssign O),
            FirstQuery.mass_wp (C.compile QProg.qAssign O)]
        exact iht _
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_expect_assertion_ωSup
        (whileRecWP.chain (wp (FirstQuery.cut C)) (wp_mono _) g θ) Δ)
    rw [wp_qWhile]
    apply le_of_tendsto
      (show Tendsto (fun t ↦ FirstQuery.mass Δ (whileRecWP (wp (FirstQuery.cut C)) g t θ))
        atTop _ from hlim)
    refine Eventually.of_forall fun t ↦ (hfin t Δ θ).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (expect_mono le_rfl (whileRecWP_le_wp_qWhile g (C.compile QProg.qAssign O) t θ))

/-- Whenever `k < 2 ^ n`, every classical store `τ` is excluded by at least one `k`-element target
set `S ∈ groverTargetSets n k`. -/
theorem exists_target_not_good {n k : ℕ} (hkN : k < 2 ^ n) (τ : Store Grover.Var) :
    ∃ S ∈ groverTargetSets n k, ¬ Lower.witnessStore S τ := by
  by_cases h : ∃ x : Fin (2 ^ n), τ Grover.Var.res = (x.val : ℤ)
  · obtain ⟨x, hx⟩ := h
    have hcard : k ≤ (Finset.univ.erase x : Finset (Fin (2 ^ n))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    rintro ⟨y, hyS, hy⟩
    have hxy : y = x := Fin.ext (by exact_mod_cast hy.symm.trans hx)
    subst hxy
    exact (Finset.mem_erase.mp (hSsub hyS)).1 rfl
  · have hne : (groverTargetSets n k).Nonempty :=
      Finset.powersetCard_nonempty_of_le (by simpa using hkN.le)
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, hS, fun ⟨x, _, hx⟩ ↦ h ⟨x, hx⟩⟩

/-- For `k < 2 ^ n`, probability-one correctness across all `S ∈ groverTargetSets n k` forces the
zero-query aborted circuit `FirstQuery.cut C` to have zero output trace on every initial state. -/
theorem cut_trace_eq_zero {n m w k : ℕ} {C : Circuit n m w}
    (hkN : k < 2 ^ n) (cor : Correct C k) (Δ : CQState (Store Grover.Var) (2 ^ w)) :
    ((interp (FirstQuery.cut C)).toStateFun
      ((interp (.qSet : QProg Grover.Var (2 ^ w))).toStateFun Δ)).trace = 0 := by
  classical
  let δ := (interp (.qSet : QProg Grover.Var (2 ^ w))).toStateFun Δ
  let out := (interp (FirstQuery.cut C)).toStateFun δ
  change out.trace = 0
  rw [CQState.trace_eq_tsum]
  have hzero (τ : Store Grover.Var) : (out τ).trace = 0 := by
    obtain ⟨S, hS, hnot⟩ := exists_target_not_good hkN τ
    let p (σ : Store Grover.Var) : Prop := ¬ Lower.witnessStore S σ
    let θ : CQAssertion (Store Grover.Var) (2 ^ w) := fun σ ↦ ⌜p σ⌝
    have hcb := cut_below (groverParallelMarkingOracle m S) C δ θ
    rw [FirstQuery.mass_wp, FirstQuery.mass_wp] at hcb
    have hrhs : FirstQuery.mass
        ((interp (C.compile QProg.qAssign (groverParallelMarkingOracle m S))).toStateFun δ) θ = 0 := by
      change ENNReal.ofReal (expect ((interp (Lower.program C S)).toStateFun Δ) θ) = 0
      rw [expect_ofProp]
      have hbad := (Lower.correct_output_mass cor hS Δ).2
      change (((interp (Lower.program C S)).toStateFun Δ).restrict p).trace = 0 at hbad
      simp [hbad]
    have hlhs0 : FirstQuery.mass out θ = 0 := le_antisymm (hcb.trans hrhs.le) bot_le
    have hrest_zero : (out.restrict p).trace = 0 := by
      have hexp : expect out θ = ((out.restrict p).trace : ℝ) := by
        change expect out (fun σ ↦ ⌜p σ⌝) = _
        rw [expect_ofProp]
      have hreal : ((out.restrict p).trace : ℝ) ≤ 0 := by
        rw [← hexp]
        exact ENNReal.ofReal_eq_zero.mp hlhs0
      exact NNReal.coe_eq_zero.mp (le_antisymm hreal (out.restrict p).trace.coe_nonneg)
    have hle_sum : ((out.restrict p) τ).trace ≤ (out.restrict p).trace := by
      rw [CQState.trace_eq_tsum]
      exact (out.restrict p).summable_trace.le_tsum τ (fun _ _ ↦ zero_le)
    have htau : ((out.restrict p) τ).trace = 0 := le_antisymm (hle_sum.trans hrest_zero.le) zero_le
    simpa [CQState.restrict, p, hnot] using htau
  simp [hzero]

/-- Pointwise trace lower bound: for `k < 2 ^ n`, every target set `S ∈ groverTargetSets n k`,
and every initial state `Δ`, the expected oracle rounds are at least `Δ.trace`. -/
theorem trace_le_expected_rounds_pointwise {n m w k : ℕ} {C : Circuit n m w}
    (hkN : k < 2 ^ n) (cor : Correct C k)
    {S : Finset (Fin (2 ^ n))} (hS : S ∈ groverTargetSets n k)
    (Δ : CQState (Store Grover.Var) (2 ^ w)) :
    (Δ.trace : ℝ≥0∞) ≤
      expectedCost (CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (Lower.program C S) Δ := by
  let δ := (interp (.qSet : QProg Grover.Var (2 ^ w))).toStateFun Δ
  let O := groverParallelMarkingOracle m S
  have hl := FirstQuery.cut_loss O C δ ⊤
  rw [FirstQuery.mass_wp, FirstQuery.mass_wp] at hl
  have hfull : FirstQuery.mass ((interp (C.compile QProg.qAssign O)).toStateFun δ) ⊤ =
      (Δ.trace : ℝ≥0∞) := by
    change ENNReal.ofReal (expect ((interp (Lower.program C S)).toStateFun Δ) ⊤) = _
    rw [expect_top, (Lower.correct_output_mass cor hS Δ).1, ENNReal.ofReal_coe_nnreal]
  have hcut0 : FirstQuery.mass ((interp (FirstQuery.cut C)).toStateFun δ) ⊤ = 0 := by
    change ENNReal.ofReal (expect ((interp (FirstQuery.cut C)).toStateFun δ) ⊤) = 0
    rw [expect_top, cut_trace_eq_zero hkN cor Δ]
    simp
  have hcost_eq : expectedCost (CostModel.ofEmbeddedOracle O) (C.compile QProg.qAssign O) δ =
      expectedCost (CostModel.ofEmbeddedOracle O) (Lower.program C S) Δ := by
    simp [Lower.program, expectedCost_qSeq, expectedCost_qSet, CostModel.ofEmbeddedOracle, δ, O]
  rw [hfull, hcut0, zero_add, hcost_eq] at hl
  exact hl

/-- Pointwise unconditional one-round floor: for `k < 2 ^ n`, EVERY `S ∈ groverTargetSets n k`,
and EVERY initial classical store `σ`, `1 ≤ expectedCost ... (program C S) (seed w σ)`. -/
theorem one_le_expected_rounds_pointwise {n m w k : ℕ} {C : Circuit n m w}
    (hkN : k < 2 ^ n) (cor : Correct C k)
    {S : Finset (Fin (2 ^ n))} (hS : S ∈ groverTargetSets n k)
    (σ : Store Grover.Var) :
    (1 : ℝ≥0∞) ≤
      expectedCost (CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (Lower.program C S) (seed w σ) := by
  simpa [seed_trace] using trace_le_expected_rounds_pointwise hkN cor hS (seed w σ)

/-- Unconditional one-round floor on the uniform-average expected oracle rounds (`1 ≤ mean`). -/
theorem one_le_mean_expected_rounds {n m w k : ℕ} {C : Circuit n m w}
    (hkN : k < 2 ^ n) (cor : Correct C k) (σ : Store Grover.Var) :
    (1 : ℝ≥0∞) ≤ Actual.mean C k σ := by
  unfold Actual.mean
  have hcard : 0 < (groverTargetSets n k).card := Finset.card_pos.mpr (by
    apply Finset.powersetCard_nonempty_of_le
    simpa using hkN.le)
  have hcard_ne0 : ((groverTargetSets n k).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hcard_ne_top : ((groverTargetSets n k).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ((groverTargetSets n k).card : ℝ≥0∞) ≤
      ∑ S ∈ groverTargetSets n k,
        expectedCost (CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
          (Lower.program C S) (seed w σ) := by
    calc
      ((groverTargetSets n k).card : ℝ≥0∞) =
          ∑ _S ∈ groverTargetSets n k, (1 : ℝ≥0∞) := by simp
      _ ≤ _ := Finset.sum_le_sum fun S hS ↦ one_le_expected_rounds_pointwise hkN cor hS σ
  calc
    (1 : ℝ≥0∞) = ((groverTargetSets n k).card : ℝ≥0∞) / (groverTargetSets n k).card :=
      (ENNReal.div_self hcard_ne0 hcard_ne_top).symm
    _ ≤ _ := ENNReal.div_le_div_right hsum _

/-- Unconditional one-round floor for any `AvgOracleCostBound` certificate (`1 ≤ q`). -/
theorem one_le_finite_avg_bound {n m w k : ℕ} {C : Circuit n m w} {q : ℝ}
    (hkN : k < 2 ^ n) (cor : Correct C k) (cost : AvgBound C k q) :
    (1 : ℝ) ≤ q := by
  let σ : Store Grover.Var := fun _ ↦ 0
  obtain ⟨z, hz, hq⟩ := cost
  have hcard : 0 < (groverTargetSets n k).card := Finset.card_pos.mpr (by
    apply Finset.powersetCard_nonempty_of_le
    simpa using hkN.le)
  have hpt (S) (hS : S ∈ groverTargetSets n k) : (1 : ℝ) ≤ (z S : ℝ) := by
    have h1 := one_le_expected_rounds_pointwise hkN cor hS σ
    have h2 : expectedCost (CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (Lower.program C S) (seed w σ) ≤ (z S : ℝ≥0∞) := by
      simpa [seed_trace] using hz S hS (seed w σ)
    have h3 : (1 : ℝ≥0∞) ≤ (z S : ℝ≥0∞) := h1.trans h2
    exact_mod_cast ENNReal.coe_le_coe.mp h3
  have havg : (1 : ℝ) ≤ (∑ S ∈ groverTargetSets n k, (z S : ℝ)) / (groverTargetSets n k).card := by
    rw [le_div_iff₀ (by exact_mod_cast hcard)]
    calc
      (1 : ℝ) * (groverTargetSets n k).card = ∑ _S ∈ groverTargetSets n k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hpt
  exact havg.trans hq

/-! ## Part 3: Combined `max 1 (sharpBound n m k)` Theorems -/

/-- Combined finite-`n` extended-real lower bound incorporating BOTH Remark 3.3 sharpenings:
`max 1 (ENNReal.ofReal (sharpBound n m k)) ≤ Actual.mean C k σ` for all `0 < m`, `0 < k < 2 ^ n`. -/
theorem actual_expected_rounds_max {n m w k : ℕ} {C : Circuit n m w}
    (hm : 0 < m) (hk : 0 < k) (hkN : k < 2 ^ n) (cor : Correct C k) (σ : Store Grover.Var) :
    max (1 : ℝ≥0∞) (ENNReal.ofReal (sharpBound n m k)) ≤ Actual.mean C k σ :=
  max_le (one_le_mean_expected_rounds hkN cor σ)
    (actual_expected_rounds_sharp hm hk hkN.le cor σ)

/-- Combined finite-`n` real lower bound for `AvgOracleCostBound` incorporating BOTH Remark 3.3
sharpenings: `max 1 (sharpBound n m k) ≤ q` for all `0 < m`, `0 < k < 2 ^ n`. -/
theorem finite_max {n m w k : ℕ} {C : Circuit n m w} {q : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hkN : k < 2 ^ n)
    (cor : Correct C k) (cost : AvgBound C k q) :
    max (1 : ℝ) (sharpBound n m k) ≤ q :=
  max_le (one_le_finite_avg_bound hkN cor cost)
    (finite_sharp hm hk hkN.le cor cost)

#print axioms profile_antitone
#print axioms profile_arccos_sqrt_eq_self
#print axioms profile_le_c_mul_cos_sq
#print axioms potential_le_profile_arccos_sqrt
#print axioms tree_accounting_sharp
#print axioms completion_le_queries_sharp
#print axioms finiteBound_le_sharpBound
#print axioms sharpBound_eq_half
#print axioms actual_expected_rounds_sharp
#print axioms actual_expected_rounds_half
#print axioms finite_sharp
#print axioms finite_half
#print axioms cut_below
#print axioms exists_target_not_good
#print axioms cut_trace_eq_zero
#print axioms trace_le_expected_rounds_pointwise
#print axioms one_le_expected_rounds_pointwise
#print axioms one_le_mean_expected_rounds
#print axioms one_le_finite_avg_bound
#print axioms actual_expected_rounds_max
#print axioms finite_max

end P1Upgrade.FiniteSharpLower
