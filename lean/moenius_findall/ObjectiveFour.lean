import GeneralizedValue
import JointFindAllCore
import Mathlib

/-! The four-target objective, independently of the representation premise. -/

open Filter Topology
namespace FiniteJohnson.AsymptoticFour
open GroverParallel JointFindAllCore

noncomputable def multiplicityRatio (i : ℕ) (x : ℝ) : ℝ :=
  match i with
  | 0 => 24*x^4/((1-x)*(1-2*x)*(1-3*x))
  | 1 => 24*x^3/((1-x)*(1-2*x)*(1-3*x))
  | 2 => 12*x^2/((1-2*x)*(1-3*x))
  | 3 => 4*x/(1-3*x)
  | _ => 0

noncomputable def normalizedDelta (i : ℕ) (x : ℝ) : ℝ :=
  (1-2*(i:ℝ)*x)/(2*Real.sqrt (4-(i:ℝ))*Real.sqrt (1-(4+(i:ℝ))*x))

noncomputable def objectiveAt (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 4, c i*normalizedDelta i x*(1-multiplicityRatio i x)

noncomputable def objective44 : ℝ :=
  (1/2:ℝ)*(c44 0/2+c44 1/Real.sqrt 3+c44 2/Real.sqrt 2+c44 3)

lemma objectiveAt_zero (c : ℕ → ℝ) :
    objectiveAt c 0 = (1/2:ℝ)*(c 0/2+c 1/Real.sqrt 3+c 2/Real.sqrt 2+c 3) := by
  norm_num [objectiveAt, normalizedDelta, multiplicityRatio, Finset.sum_range_succ]
  ring

lemma objectiveAt_continuous (c : ℕ → ℝ) : ContinuousAt (objectiveAt c) 0 := by
  unfold objectiveAt
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold normalizedDelta multiplicityRatio
  fun_prop (disch := norm_num)

lemma choose_four (N : ℕ) (hN : 4 ≤ N) :
    (N.choose 4:ℝ) = (N:ℝ)*((N:ℝ)-1)*((N:ℝ)-2)*((N:ℝ)-3)/24 := by
  have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose N 4)
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_sub (by omega : 3 ≤ N),
    Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ N)] at h
  nlinarith [h]

lemma choose_three (N : ℕ) (hN : 4 ≤ N) :
    (N.choose 3:ℝ) = (N:ℝ)*((N:ℝ)-1)*((N:ℝ)-2)/6 := by
  have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose N 3)
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ N)] at h
  nlinarith [h]

lemma multiplicityRatio_formula (N i : ℕ) (hN : 8 ≤ N) (hi : i < 4) :
    (N.choose i:ℝ)/(N.choose 4:ℝ) = multiplicityRatio i (1/(N:ℝ)) := by
  have hn : (8:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (N:ℝ) ≠ 0 := by linarith
  have h1 : (N:ℝ)-1 ≠ 0 := by linarith
  have h2 : (N:ℝ)-2 ≠ 0 := by linarith
  have h3 : (N:ℝ)-3 ≠ 0 := by linarith
  interval_cases i <;>
    norm_num [multiplicityRatio, choose_four N (by omega), choose_three N (by omega),
      Nat.cast_choose_two] <;>
    field_simp [h0,h1,h2,h3] <;> ring

lemma normalizedDelta_formula (N i : ℕ) (hN : 8 ≤ N) (hi : i < 4) :
    jdelta N 3 i/Real.sqrt (N:ℝ) = normalizedDelta i (1/(N:ℝ)) := by
  have hn : (8:ℝ) ≤ N := by exact_mod_cast hN
  have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast (by omega : i ≤ 3)
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have h0 : (N:ℝ) ≠ 0 := by linarith
  have hr : Real.sqrt (N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr4 : Real.sqrt (4-(i:ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hrs : Real.sqrt ((N:ℝ)-4-i) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsq : (Real.sqrt (N:ℝ))^2=(N:ℝ) := Real.sq_sqrt (by linarith)
  have he : 1-(4+(i:ℝ))*(1/(N:ℝ))=((N:ℝ)-4-i)/(N:ℝ) := by field_simp [h0]; ring
  unfold jdelta jc normalizedDelta
  norm_num only [Nat.cast_ofNat]
  rw [he, Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ N)]
  have hm : (4-(i:ℝ))*((N:ℝ)-3-1-i) = (4-(i:ℝ))*((N:ℝ)-4-i) := by ring
  rw [hm, Real.sqrt_mul (by linarith : (0:ℝ) ≤ 4-(i:ℝ))]
  field_simp [h0,hr,hr4,hrs]
  nlinarith [hsq]

theorem objective_formula (N : ℕ) (hN : 8 ≤ N) (c : ℕ → ℝ) :
    gapValue N 3 c/Real.sqrt (N:ℝ) = objectiveAt c (1/(N:ℝ)) := by
  unfold gapValue objectiveAt
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 4 := Finset.mem_range.mp hi
  rw [← multiplicityRatio_formula N i hN hi', ← normalizedDelta_formula N i hN hi']
  unfold gapDelta
  ring

theorem objective_limit (c : ℕ → ℝ) :
    Tendsto (fun N : ℕ => gapValue N 3 c/Real.sqrt (N:ℝ)) atTop
      (𝓝 ((1/2:ℝ)*(c 0/2+c 1/Real.sqrt 3+c 2/Real.sqrt 2+c 3))) := by
  have hinv : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop))
  have ht := (objectiveAt_continuous c).tendsto.comp hinv
  rw [objectiveAt_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 8] with N hN
  exact (objective_formula N hN c).symm

theorem objective44_limit :
    Tendsto (fun N : ℕ => gapValue N 3 c44/Real.sqrt (N:ℝ)) atTop (𝓝 objective44) :=
  objective_limit c44

end FiniteJohnson.AsymptoticFour
