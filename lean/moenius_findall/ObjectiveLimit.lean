import NormalizedTwo
import Mathlib

/-! The exact objective and its limit for two targets. -/

open Filter Topology
namespace FiniteJohnson.AsymptoticTwo
open GroverParallel NormalizedTwo

noncomputable def objectiveAt (c₀ c₁ x : ℝ) : ℝ :=
  c₀ / (2 * Real.sqrt 2) * (1 - 2*x^2/(1-x)) / Real.sqrt (1-2*x) +
  c₁ / 2 * (1-2*x) / Real.sqrt (1-3*x) * (1-2*x/(1-x))

lemma objectiveAt_zero (c₀ c₁ : ℝ) :
    objectiveAt c₀ c₁ 0 = (1/2:ℝ)*(c₀/Real.sqrt 2+c₁) := by
  simp [objectiveAt]
  ring

lemma objectiveAt_continuous (c₀ c₁ : ℝ) : ContinuousAt (objectiveAt c₀ c₁) 0 := by
  unfold objectiveAt
  fun_prop (disch := norm_num)

lemma objective_formula (N : ℕ) (hN : 4 ≤ N) (c₀ c₁ : ℝ) :
    gapValue N 1 (twoWeights c₀ c₁) / Real.sqrt (N:ℝ) =
      objectiveAt c₀ c₁ (1/(N:ℝ)) := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (N:ℝ) ≠ 0 := by linarith
  have h1 : (N:ℝ)-1 ≠ 0 := by linarith
  have h2 : (N:ℝ)-2 ≠ 0 := by linarith
  have hr : Real.sqrt (N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr2 : Real.sqrt ((N:ℝ)-2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr3 : Real.sqrt ((N:ℝ)-3) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : (Real.sqrt (N:ℝ))^2=(N:ℝ) := Real.sq_sqrt (by linarith)
  have he2 : 1-2*(1/(N:ℝ))=((N:ℝ)-2)/(N:ℝ) := by field_simp [h0]
  have he3 : 1-3*(1/(N:ℝ))=((N:ℝ)-3)/(N:ℝ) := by field_simp [h0]
  have he1 : 1-1/(N:ℝ)=((N:ℝ)-1)/(N:ℝ) := by field_simp [h0]
  simp only [gapValue, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, gapDelta, twoWeights, Nat.choose_zero_right, Nat.choose_one_right]
  rw [(delta_forms N).1, (delta_forms N).2]
  simp only [show (1:ℕ)+1=2 from rfl, Nat.cast_choose_two]
  unfold objectiveAt
  rw [he2,he3,he1,Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ N),
    Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ N)]
  field_simp [h0,h1,h2,hr,hr2,hr3,hs]
  ring_nf
  simp only [hsq]
  ring

/-- The objective limit holds along all natural address sizes, not only powers of two. -/
theorem objective_limit (c₀ c₁ : ℝ) :
    Tendsto (fun N : ℕ => gapValue N 1 (twoWeights c₀ c₁) / Real.sqrt (N:ℝ))
      atTop (𝓝 ((1/2:ℝ)*(c₀/Real.sqrt 2+c₁))) := by
  have hinv : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop))
  have ht := (objectiveAt_continuous c₀ c₁).tendsto.comp hinv
  rw [objectiveAt_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 4] with N hN
  exact (objective_formula N hN c₀ c₁).symm

end FiniteJohnson.AsymptoticTwo
