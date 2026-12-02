import JointFindAllCore

/-!
Exact finite-N three-vertex parity-block algebra for two targets and two slots.
The identification of these blocks with the full subset representation is a
separate obligation. No theorem in this module claims that identification.
-/

open scoped Matrix
namespace FiniteJohnson
open JointFindAllCore

noncomputable def finiteFactor (N : ℝ) : ℝ :=
  (Real.sqrt (N - 2) * Real.sqrt (N - 3)) / (N - 1)

noncomputable def edge22 (N c₀ c₁ : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt 2 * finiteFactor N * c₀ + 2 / (N - 1) * c₁
  | 1 => 2 / (N - 1) * c₀ + Real.sqrt 2 * finiteFactor N * c₁
  | _ => 0

lemma finiteFactor_nonneg (N : ℝ) (hN : 4 ≤ N) : 0 ≤ finiteFactor N := by
  unfold finiteFactor
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith)

lemma sqrt_product_bounds (N : ℝ) (hN : 4 ≤ N) :
    N - 3 ≤ Real.sqrt (N - 2) * Real.sqrt (N - 3) ∧
    Real.sqrt (N - 2) * Real.sqrt (N - 3) + Real.sqrt 2 ≤ N - 1 := by
  have hu : 0 ≤ Real.sqrt (N - 2) := Real.sqrt_nonneg _
  have hv : 0 ≤ Real.sqrt (N - 3) := Real.sqrt_nonneg _
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hu2 : (Real.sqrt (N - 2)) ^ 2 = N - 2 := Real.sq_sqrt (by linarith)
  have hv2 : (Real.sqrt (N - 3)) ^ 2 = N - 3 := Real.sq_sqrt (by linarith)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt (N - 2) * Real.sqrt (N - 3) := mul_nonneg hu hv
  have hp2 : (Real.sqrt (N - 2) * Real.sqrt (N - 3)) ^ 2 = (N - 2) * (N - 3) := by
    rw [mul_pow, hu2, hv2]
  have hslt : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  constructor
  · nlinarith
  · have hpos : 0 ≤ N - 1 - Real.sqrt 2 := by linarith
    have hdiff : 0 ≤ (N - 1) * (3 - 2 * Real.sqrt 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma finite_coeff_sum_le (N : ℝ) (hN : 4 ≤ N) :
    Real.sqrt 2 * finiteFactor N + 2 / (N - 1) ≤ Real.sqrt 2 := by
  have hden : 0 < N - 1 := by linarith
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := (sqrt_product_bounds N hN).2
  have hm := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg 2)
  unfold finiteFactor
  have heq : Real.sqrt 2 * ((Real.sqrt (N-2) * Real.sqrt (N-3))/(N-1)) + 2/(N-1) =
      (Real.sqrt 2 * (Real.sqrt (N-2) * Real.sqrt (N-3)) + 2)/(N-1) := by ring
  rw [heq, div_le_iff₀ hden]
  nlinarith

/-- The finite-N mixing of the two gap multipliers is a contraction
relative to the limiting squared norm `2*(c₀²+c₁²)`. -/
theorem edge22_sq_le (N c₀ c₁ : ℝ) (hN : 4 ≤ N) :
    (edge22 N c₀ c₁ 0)^2 + (edge22 N c₀ c₁ 1)^2 ≤ 2 * (c₀^2 + c₁^2) := by
  let a := Real.sqrt 2 * finiteFactor N
  let b := 2 / (N - 1)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (finiteFactor_nonneg N hN)
  have hb : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg (by norm_num) (by linarith)
  have hab : a + b ≤ Real.sqrt 2 := finite_coeff_sum_le N hN
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (a + b)^2 ≤ 2 := by nlinarith
  have hcross : 0 ≤ a * b * (c₀ - c₁)^2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_right hsq (add_nonneg (sq_nonneg c₀) (sq_nonneg c₁))
  change (a*c₀+b*c₁)^2+(b*c₀+a*c₁)^2 ≤ _
  nlinarith

lemma three_path_l2 (y₀ y₁ : ℝ) (h : y₀^2+y₁^2 ≤ 1) (x : Fin 3 → ℝ) :
    sqNorm (tridiagApply 2 (fun t => if t = 0 then y₀ else y₁) x) ≤ sqNorm x := by
  simp only [sqNorm, Fin.sum_univ_succ, tridiagApply]
  norm_num
  nlinarith [sq_nonneg (y₁*x 0-y₀*x 2), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
    mul_nonneg (show 0 ≤ 1-(y₀^2+y₁^2) by linarith)
      (add_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) (sq_nonneg (x 2)))]

/-- A genuine finite-N theorem for the explicit three-vertex block model. -/
theorem finite22_main_block_l2 (N c₀ c₁ : ℝ) (hN : 4 ≤ N)
    (hc : 2 * (c₀^2+c₁^2) ≤ 1) (x : Fin 3 → ℝ) :
    sqNorm (tridiagApply 2 (edge22 N c₀ c₁) x) ≤ sqNorm x := by
  have h := three_path_l2 (edge22 N c₀ c₁ 0) (edge22 N c₀ c₁ 1)
    ((edge22_sq_le N c₀ c₁ hN).trans hc) x
  have heq : tridiagApply 2 (edge22 N c₀ c₁) x =
      tridiagApply 2 (fun t => if t = 0 then edge22 N c₀ c₁ 0 else edge22 N c₀ c₁ 1) x := by
    funext i
    fin_cases i <;> norm_num [tridiagApply]
  rw [heq]
  exact h

/-- Rational multipliers with strict limiting slack. -/
theorem finite22_rational_block (N : ℝ) (hN : 4 ≤ N) (x : Fin 3 → ℝ) :
    sqNorm (tridiagApply 2 (edge22 N (51/125) (577/1000)) x) ≤ sqNorm x :=
  finite22_main_block_l2 N _ _ hN (by norm_num) x

/-- Nonnegative gaps do not imply entrywise convergence from below. -/
theorem finite22_entry_counterexample :
    edge22 16 0 (1/2) 0 = 1/15 ∧ Real.sqrt 2*(0:ℝ) = 0 := by
  norm_num [edge22]

/-- The remaining nontrivial two-slot block has one edge. -/
theorem finite22_aux_edge_sq (N c₀ c₁ : ℝ) (hN : 4 ≤ N)
    (hc : 2*(c₀^2+c₁^2) ≤ 1) :
    (c₁*Real.sqrt (2*(N-4)/(N-3)))^2 ≤ 1 := by
  have hd : 0 < N-3 := by linarith
  have harg : 0 ≤ 2*(N-4)/(N-3) := div_nonneg (by linarith) hd.le
  have hargu : 2*(N-4)/(N-3) ≤ 2 := by
    rw [div_le_iff₀ hd]
    linarith
  rw [mul_pow, Real.sq_sqrt harg]
  have hm := mul_le_mul_of_nonneg_left hargu (sq_nonneg c₁)
  nlinarith [sq_nonneg c₀]

/-- A quadratic potential on the raw primitive ladder. -/
def rawK22 (N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2*(N-3), 4, 0; N-3, N, 1; 0, 2*(N-2), 2]

noncomputable def quadCoeff22 (N d₀ d₁ : ℝ) : ℝ :=
  ((N-2)*d₀-N*d₁)/(2*N*(N-1)*(N-2))

noncomputable def linCoeff22 (N d₀ d₁ : ℝ) : ℝ :=
  d₁/(N-2)-(N-2)*quadCoeff22 N d₀ d₁

noncomputable def rawG22 (N d₀ d₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  linCoeff22 N d₀ d₁ • rawK22 N + quadCoeff22 N d₀ d₁ • (rawK22 N * rawK22 N)

def sigma22 : Fin 3 → ℝ := ![1,-1,1]

noncomputable def rawM22 (N d₀ d₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => rawG22 N d₀ d₁ i j - sigma22 i * rawG22 N d₀ d₁ i j * sigma22 j

/-- Explicit finite-N coefficients, prior to the diagonal normalization. -/
theorem rawM22_entries (N d₀ d₁ : ℝ) (hN : 4 ≤ N) :
    rawM22 N d₀ d₁ =
      let u := (N-2)*d₀/(N*(N-1)) + d₁/((N-1)*(N-2))
      let v := 2*d₀/(N*(N-1)) + (N-3)*d₁/((N-1)*(N-2))
      !![0, 8*u, 0; 2*(N-3)*u, 0, 2*v; 0, 4*(N-2)*v, 0] := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N-1 ≠ 0 := by linarith
  have h2 : N-2 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawM22, rawG22, rawK22, sigma22, Matrix.mul_apply,
      Fin.sum_univ_succ, linCoeff22, quadCoeff22] <;>
    field_simp [h0,h1,h2] <;> ring

/-- The quadratic interpolation uses exactly the required two eigenvalue gaps. -/
theorem quadratic22_values (N d₀ d₁ : ℝ) (hN : 4 ≤ N) :
    let p := fun z => linCoeff22 N d₀ d₁*z + quadCoeff22 N d₀ d₁*z^2
    p (2*(N-1)) = d₀+d₁ ∧ p (N-2) = d₁ ∧ p 0 = 0 := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N-1 ≠ 0 := by linarith
  have h2 : N-2 ≠ 0 := by linarith
  dsimp
  constructor
  · dsimp [linCoeff22,quadCoeff22]; field_simp [h0,h1,h2]; ring
  constructor
  · dsimp [linCoeff22,quadCoeff22]; field_simp [h0,h1,h2]; ring
  · ring

lemma finiteFactor_error (N : ℝ) (hN : 4 ≤ N) :
    |finiteFactor N-1| ≤ 2/(N-1) := by
  have hd : 0 < N-1 := by linarith
  have hb := sqrt_product_bounds N hN
  have hupper : finiteFactor N ≤ 1 := by
    unfold finiteFactor
    rw [div_le_iff₀ hd]
    nlinarith [Real.sqrt_nonneg 2]
  have hlower : (N-3)/(N-1) ≤ finiteFactor N :=
    div_le_div_of_nonneg_right hb.1 hd.le
  have hid : 1-(N-3)/(N-1) = 2/(N-1) := by
    field_simp [hd.ne']
    ring
  rw [abs_of_nonpos (by linarith : finiteFactor N-1 ≤ 0)]
  linarith

lemma finite22_edge_error (N c₀ c₁ C : ℝ) (hN : 4 ≤ N)
    (hc₀ : |c₀| ≤ C) (hc₁ : |c₁| ≤ C) :
    |edge22 N c₀ c₁ 0-Real.sqrt 2*c₀| ≤ 5*C/(N-1) := by
  have hd : 0 < N-1 := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₀
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsu : Real.sqrt 2 ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hf := finiteFactor_error N hN
  have hleft : |Real.sqrt 2*(finiteFactor N-1)*c₀| ≤ 3*C/(N-1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    calc
      Real.sqrt 2* |finiteFactor N-1| * |c₀| ≤ (3/2)*(2/(N-1))*C := by gcongr
      _ = 3*C/(N-1) := by ring
  have hright : |2/(N-1)*c₁| ≤ 2*C/(N-1) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2/(N-1))]
    calc
      2/(N-1)* |c₁| ≤ 2/(N-1)*C := mul_le_mul_of_nonneg_left hc₁ (by positivity)
      _ = _ := by ring
  calc
    |edge22 N c₀ c₁ 0-Real.sqrt 2*c₀| =
      |Real.sqrt 2*(finiteFactor N-1)*c₀+2/(N-1)*c₁| := by congr 1; simp [edge22]; ring
    _ ≤ |Real.sqrt 2*(finiteFactor N-1)*c₀|+|2/(N-1)*c₁| := abs_add_le _ _
    _ ≤ 3*C/(N-1)+2*C/(N-1) := add_le_add hleft hright
    _ = _ := by ring

/-- Quantitative O(1/N) block perturbation, with an explicit constant. -/
theorem finite22_perturbation_l2 (N c₀ c₁ C : ℝ) (hN : 4 ≤ N)
    (hc₀ : |c₀| ≤ C) (hc₁ : |c₁| ≤ C) (x : Fin 3 → ℝ) :
    sqNorm (tridiagApply 2
      (fun t => edge22 N c₀ c₁ t - (if t = 0 then Real.sqrt 2*c₀ else Real.sqrt 2*c₁)) x) ≤
      (10*C/(N-1))^2 * sqNorm x := by
  have hd : 0 < N-1 := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans hc₀
  have h₀ := finite22_edge_error N c₀ c₁ C hN hc₀ hc₁
  have h₁ : |edge22 N c₀ c₁ 1-Real.sqrt 2*c₁| ≤ 5*C/(N-1) := by
    simpa [edge22, add_comm] using finite22_edge_error N c₁ c₀ C hN hc₁ hc₀
  apply schur_test_tridiag_l2 2 _ (fun _ => 1) (10*C/(N-1))
    (by positivity) (fun _ => by norm_num)
  have hA : 0 ≤ 5*C/(N-1) := div_nonneg (mul_nonneg (by norm_num) hC) hd.le
  have htwo : 10*C/(N-1) = 5*C/(N-1)+5*C/(N-1) := by ring
  intro i
  fin_cases i
  · norm_num [tridiagApply]
    rw [htwo]
    exact h₀.trans (le_add_of_nonneg_right hA)
  · norm_num [tridiagApply]
    rw [htwo]
    exact add_le_add h₀ h₁
  · norm_num [tridiagApply]
    rw [htwo]
    exact h₁.trans (le_add_of_nonneg_right hA)

/-- Substituting the one-slot-normalized gaps into the exact raw entries
and conjugating by the ladder metric gives precisely `edge22`. -/
theorem normalized22_entries (N c₀ c₁ : ℝ) (hN : 4 ≤ N) :
    let d₀ := N*c₀/(2*Real.sqrt 2*Real.sqrt (N-2))
    let d₁ := (N-2)*c₁/(2*Real.sqrt (N-3))
    4*Real.sqrt (N-3)*((N-2)*d₀/(N*(N-1))+d₁/((N-1)*(N-2))) =
      edge22 N c₀ c₁ 0 ∧
    2*Real.sqrt 2*Real.sqrt (N-2)*(2*d₀/(N*(N-1))+(N-3)*d₁/((N-1)*(N-2))) =
      edge22 N c₀ c₁ 1 := by
  have hn : N ≠ 0 := by linarith
  have hn1 : N-1 ≠ 0 := by linarith
  have hn2 : N-2 ≠ 0 := by linarith
  have hu : Real.sqrt (N-3) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hv : Real.sqrt (N-2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hu2 : (Real.sqrt (N-3))^2 = N-3 := Real.sq_sqrt (by linarith)
  have hv2 : (Real.sqrt (N-2))^2 = N-2 := Real.sq_sqrt (by linarith)
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hudiv : (N-3)/Real.sqrt (N-3) = Real.sqrt (N-3) := by
    apply (div_eq_iff hu).mpr
    nlinarith [hu2]
  have hvdiv : (N-2)/Real.sqrt (N-2) = Real.sqrt (N-2) := by
    apply (div_eq_iff hv).mpr
    nlinarith [hv2]
  have hsdiv : 2/Real.sqrt 2 = Real.sqrt 2 := by
    apply (div_eq_iff hs).mpr
    nlinarith [hs2]
  dsimp only
  constructor
  · calc
      _ = (2/Real.sqrt 2)*((N-2)/Real.sqrt (N-2))*Real.sqrt (N-3)*c₀/(N-1) + 2*c₁/(N-1) := by
        field_simp [hn,hn1,hn2,hu,hv,hs] <;> ring
      _ = _ := by rw [hsdiv,hvdiv]; simp [edge22,finiteFactor] <;> ring
  · calc
      _ = 2*c₀/(N-1) + Real.sqrt 2*Real.sqrt (N-2)*((N-3)/Real.sqrt (N-3))*c₁/(N-1) := by
        field_simp [hn,hn1,hn2,hu,hv,hs] <;> ring
      _ = _ := by rw [hudiv]; simp [edge22,finiteFactor] <;> ring

#print axioms edge22_sq_le
#print axioms finite22_main_block_l2
#print axioms finite22_rational_block
#print axioms finite22_entry_counterexample
#print axioms finite22_aux_edge_sq
#print axioms rawM22_entries
#print axioms quadratic22_values
#print axioms normalized22_entries
#print axioms finite22_perturbation_l2
end FiniteJohnson
