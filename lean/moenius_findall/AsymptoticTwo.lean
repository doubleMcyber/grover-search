import ObjectiveLimit

/-! An unconditional two-target, two-slot Find-All floor. -/

open QuantumComputation.Specs Operator ResourceCounting Filter Real
open QuantumComputation.Specs.Grover (Var)
open scoped Topology NNReal NNRat
namespace FiniteJohnson.AsymptoticTwo
open GroverParallel NormalizedTwo

noncomputable def baseline22 : ℝ :=
  (Real.pi/4)*(1+1/Real.sqrt 2)/Real.sqrt 2

noncomputable def johnson22 : ℝ := (Real.sqrt 3/4)/baseline22

lemma baseline22_pos : 0 < baseline22 := by
  unfold baseline22
  positivity

lemma vanilla22 (n : ℕ) :
    vanillaFindAllCost n 2 2 = baseline22 * Real.sqrt ((2^n:ℕ):ℝ) := by
  have hi : Finset.Icc 1 2 = {1,2} := by decide
  have hh : groverHarmonicSqrtSum 2 = 1+1/Real.sqrt 2 := by
    norm_num [groverHarmonicSqrtSum,hi]
  unfold vanillaFindAllCost baseline22
  rw [hh]
  norm_num only [Nat.cast_ofNat]
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

/-- Every normalized feasible pair gives a floor against the actual filler predicate. -/
theorem relCost_floor_of_normalized (c₀ c₁ : ℝ) (hc : 2*(c₀^2+c₁^2) ≤ 1)
    (F : FindAllFiller) (hF : SolvesFindAll F) (hcell : F.cells 2 2 = true) :
    ((1/2:ℝ)*(c₀/Real.sqrt 2+c₁))/baseline22 ≤ (F.relCost 2 2 : ℝ) := by
  obtain ⟨hcor,hcost⟩ := hF
  obtain ⟨n₀,hn₀⟩ := hcost hcell
  have hpow : Tendsto (fun n : ℕ => (2^n:ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self : n < 2^n).le) tendsto_id
  have hlim := (objective_limit c₀ c₁).comp hpow
  have hfinite : ∀ᶠ n : ℕ in atTop,
      gapValue (2^n) 1 (twoWeights c₀ c₁) / Real.sqrt ((2^n:ℕ):ℝ) ≤
        (F.relCost 2 2 : ℝ)*baseline22 := by
    filter_upwards [eventually_ge_atTop (max n₀ 4)] with n hn
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hN : 4 ≤ 2^n := by have := Nat.lt_two_pow_self (n := n); omega
    have hkN : 2 ≤ 2^n := by omega
    have hmeets : MeetsFindAllSpec 2 (F.circuit n 2 2) :=
      fun S hS => hcor (by omega) hcell hkN hS
    have hf := finite_two_slot hN c₀ c₁ hc (F.circuit n 2 2) hmeets
      ((F.relCost 2 2 : ℝ)*vanillaFindAllCost n 2 2) (hn₀ n hn0 hkN)
    have hs : 0 < Real.sqrt ((2^n:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hs]
    rw [vanilla22] at hf
    nlinarith [hf]
  apply (div_le_iff₀ baseline22_pos).mpr
  exact le_of_tendsto hlim hfinite

/-- Kernel-checked improved Find-All floor, with no finite-certificate premise. -/
theorem solvesFindAll_two_two (F : FindAllFiller) (hF : SolvesFindAll F)
    (hcell : F.cells 2 2 = true) : johnson22 ≤ (F.relCost 2 2 : ℝ) := by
  have hopt := JointFindAllCore.cell_2_2_johnson_opt_attained
  dsimp only at hopt
  have h := relCost_floor_of_normalized (1/Real.sqrt 6) (1/Real.sqrt 3)
    hopt.1.le F hF hcell
  rw [hopt.2] at h
  exact h

lemma johnson22_closed_form :
    johnson22 = Real.sqrt 6 / (Real.pi*(1+1/Real.sqrt 2)) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hh : 1+1/Real.sqrt 2 ≠ 0 := (by positivity : (0:ℝ) < 1+1/Real.sqrt 2).ne'
  have hm : Real.sqrt 3*Real.sqrt 2=Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  unfold johnson22 baseline22
  field_simp [hs2,hp,hh]
  nlinarith [hm]

/-- This improves the allC floor in this cell. -/
theorem johnson22_gt_allC : (2/Real.pi)/Real.sqrt 2 < johnson22 := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hlo2 : (141/100:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlo3 : (173/100:ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv : 1/Real.sqrt 2 < (100/141:ℝ) := by
    rw [div_lt_iff₀ hs2]
    linarith
  have hh : 1+1/Real.sqrt 2 < Real.sqrt 3 := by linarith
  unfold johnson22
  rw [lt_div_iff₀ baseline22_pos]
  have he : (2/Real.pi/Real.sqrt 2)*baseline22=(1+1/Real.sqrt 2)/4 := by
    unfold baseline22
    field_simp [hs2.ne',Real.pi_pos.ne']
    nlinarith [hsq]
  rw [he]
  linarith

/-- The reveal floor allD remains stronger in this cell. -/
theorem johnson22_lt_allD :
    johnson22 < (1/2+1/Real.pi)/(1+1/Real.sqrt 2) :=
  JointFindAllCore.cell_2_2_strict_separation

end FiniteJohnson.AsymptoticTwo
