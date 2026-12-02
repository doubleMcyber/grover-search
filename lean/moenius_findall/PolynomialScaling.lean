import BlockRegularity

/-! Exact rescaling of the original interpolation polynomial. -/

open scoped Matrix Polynomial
namespace FiniteJohnson.FourBlocks
open GroverParallel AsymptoticFour Polynomial

lemma basisDivisor_scale (x y n : ℝ) (hn : n ≠ 0) :
    (Lagrange.basisDivisor x y).comp (C n*X)=Lagrange.basisDivisor (x/n) (y/n) := by
  by_cases hxy : x=y
  · subst y
    simp [Lagrange.basisDivisor]
  have hneq := sub_ne_zero.mpr hxy
  have hinv : (x/n-y/n)⁻¹=n*(x-y)⁻¹ := by rw [← sub_div,inv_div]; rfl
  simp only [Lagrange.basisDivisor,mul_comp,sub_comp,C_comp,X_comp,hinv]
  ext k
  rcases k with _ | k
  · norm_num only [coeff_C_mul,coeff_sub,coeff_X,coeff_C]
    simp only [ite_true,ite_false,mul_zero,mul_one,sub_zero,zero_sub]
    field_simp [hn,hneq]
  · rcases k with _ | k
    · norm_num only [coeff_C_mul,coeff_sub,coeff_X,coeff_C]
      simp only [ite_true,ite_false,mul_zero,mul_one,sub_zero,zero_sub]
      ring
    · norm_num only [coeff_C_mul,coeff_sub,coeff_X,coeff_C]
      have h₁ : ¬1=k+1+1 := by omega
      have h₀ : ¬k+1+1=0 := by omega
      simp [h₁,h₀]

lemma lagrange_basis_scale {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    (j : ι) (n : ℝ) (hn : n ≠ 0) :
    Lagrange.basis s (fun i => v i/n) j=(Lagrange.basis s v j).comp (C n*X) := by
  simp only [Lagrange.basis,prod_comp]
  apply Finset.prod_congr rfl
  intro k _
  exact (basisDivisor_scale _ _ _ hn).symm

theorem interpolate_scale {ι : Type} [DecidableEq ι] (s : Finset ι) (v w : ι → ℝ)
    (n u : ℝ) (hn : n ≠ 0) :
    Lagrange.interpolate s (fun i => v i/n) (fun i => w i/u)=
      C (1/u)*(Lagrange.interpolate s v w).comp (C n*X) := by
  simp only [Lagrange.interpolate_apply]
  change (∑ i ∈ s, C (w i/u)*Lagrange.basis s (fun i => v i/n) i)=
    C (1/u)*(compRingHom (C n*X)) (∑ i ∈ s, C (w i)*Lagrange.basis s v i)
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coe_compRingHom_apply,mul_comp,C_comp,lagrange_basis_scale s v j n hn]
  have hc : C (w j/u)=(C (1/u):ℝ[X])*C (w j) := by rw [← C_mul]; congr 1; ring
  rw [hc]
  ring

lemma node_reciprocal (N j : ℕ) (hN : N ≠ 0) : node j (1/(N:ℝ))=jlam N 3 j/(N:ℝ) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  unfold node jlam
  norm_num only [Nat.cast_ofNat]
  field_simp [hn]
  ring

lemma tail_reciprocal (N j : ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N) :
    tail c j (1/(N:ℝ))=gapTail N 3 c j/Real.sqrt (N:ℝ) := by
  unfold tail gapTail
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 4 := (Finset.mem_Ico.mp hi).2
  rw [← normalizedDelta_formula N i hN hi']
  unfold gapDelta
  ring

noncomputable def normalizedPoly (N : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range 5) (fun j => node j (1/(N:ℝ))) (fun j => tail c j (1/(N:ℝ)))

theorem normalizedPoly_eq_scaled (N : ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N) :
    normalizedPoly N c=C (1/Real.sqrt (N:ℝ))*(gapPoly N 3 c).comp (C (N:ℝ)*X) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold normalizedPoly gapPoly
  simp only [node_reciprocal N _ (by omega),tail_reciprocal N _ c hN]
  exact interpolate_scale _ _ _ _ _ hn

theorem eval_normalizedPoly {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N) (A : Matrix ι ι ℝ) :
    aeval ((1/(N:ℝ)) • A) (normalizedPoly N c)=
      (1/Real.sqrt (N:ℝ)) • aeval A (gapPoly N 3 c) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have harg : aeval ((1/(N:ℝ)) • A) (C (N:ℝ)*X)=A := by
    simp only [map_mul,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul]
    simp [hn]
  rw [normalizedPoly_eq_scaled N c hN,map_mul,aeval_C,aeval_comp,harg,
    Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]

end FiniteJohnson.FourBlocks
