import PairGeometry
import FiniteTwo

/-! Identification of the rational-gap potential with the full pair kernel. -/
open scoped Matrix Polynomial
namespace FiniteJohnson.PairPolynomial
open GroverParallel PairGram PairGeometry Polynomial

noncomputable def rationalWeights (N : ℕ) (d₀ d₁ : ℝ) : ℕ → ℝ
  | 0 => d₀/jdelta N 1 0
  | 1 => d₁/jdelta N 1 1
  | _ => 0

lemma delta_zero_ne (N : ℕ) (hN : 4 ≤ N) : jdelta N 1 0 ≠ 0 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hj : 0 < jc N 1 0 := by dsimp [jc]; norm_num; linarith
  have hs := Real.sqrt_pos.mpr hj
  have hnum : (0:ℝ) < (N:ℝ) := by linarith
  simpa only [jdelta,Nat.cast_zero,mul_zero,sub_zero] using
    (div_pos hnum (mul_pos (by norm_num : (0:ℝ)<2) hs)).ne'

lemma delta_one_ne (N : ℕ) (hN : 4 ≤ N) : jdelta N 1 1 ≠ 0 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hj : 0 < jc N 1 1 := by dsimp [jc]; norm_num; linarith
  unfold jdelta
  have hs := Real.sqrt_pos.mpr hj
  have hnum : (0:ℝ) < (N:ℝ)-2*1 := by linarith
  simpa only [Nat.cast_one] using
    (div_pos hnum (mul_pos (by norm_num : (0:ℝ)<2) hs)).ne'

lemma rational_delta_zero (N : ℕ) (hN : 4 ≤ N) (d₀ d₁ : ℝ) :
    gapDelta N 1 (rationalWeights N d₀ d₁) 0 = d₀ := by
  simp [gapDelta,rationalWeights,div_mul_cancel₀ _ (delta_zero_ne N hN)]

lemma rational_delta_one (N : ℕ) (hN : 4 ≤ N) (d₀ d₁ : ℝ) :
    gapDelta N 1 (rationalWeights N d₀ d₁) 1 = d₁ := by
  simp [gapDelta,rationalWeights,div_mul_cancel₀ _ (delta_one_ne N hN)]

lemma rational_tails (N : ℕ) (hN : 4 ≤ N) (d₀ d₁ : ℝ) :
    gapTail N 1 (rationalWeights N d₀ d₁) 0 = d₀+d₁ ∧
    gapTail N 1 (rationalWeights N d₀ d₁) 1 = d₁ ∧
    gapTail N 1 (rationalWeights N d₀ d₁) 2 = 0 := by
  have h₂ : gapTail N 1 (rationalWeights N d₀ d₁) 2=0 := by simp [gapTail]
  have h₀ := gapTail_sub_succ N 1 (rationalWeights N d₀ d₁) 0 (by norm_num)
  have h₁ := gapTail_sub_succ N 1 (rationalWeights N d₀ d₁) 1 (by norm_num)
  rw [rational_delta_zero N hN d₀ d₁] at h₀
  rw [rational_delta_one N hN d₀ d₁,h₂] at h₁
  exact ⟨by linarith,by linarith,h₂⟩

noncomputable def shiftedQuad (N d₀ d₁ : ℝ) : ℝ[X] :=
  C (linCoeff22 N d₀ d₁)*(X+C 2)+C (quadCoeff22 N d₀ d₁)*(X+C 2)^2

lemma rational_poly (N : ℕ) (hN : 4 ≤ N) (d₀ d₁ : ℝ) :
    gapPoly N 1 (rationalWeights N d₀ d₁) = shiftedQuad N d₀ d₁ := by
  symm
  change shiftedQuad (N:ℝ) d₀ d₁ = Lagrange.interpolate (Finset.range 3)
    (jlam N 1) (gapTail N 1 (rationalWeights N d₀ d₁))
  apply Lagrange.eq_interpolate_of_eval_eq
    (gapTail N 1 (rationalWeights N d₀ d₁))
    (show Set.InjOn (jlam N 1) (Finset.range 3) from jlam_injOn N 1 (by omega))
  · simp only [Finset.card_range]
    dsimp [shiftedQuad]
    compute_degree <;> norm_num
  · intro i hi
    have hi' : i < 3 := Finset.mem_range.mp hi
    have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
    have hval := quadratic22_values (N:ℝ) d₀ d₁ hn
    obtain ⟨h₀,h₁,h₂⟩ := rational_tails N hN d₀ d₁
    interval_cases i
    · rw [h₀]
      simp only [shiftedQuad,eval_add,eval_mul,eval_C,eval_X,eval_pow,jlam,
        Nat.cast_zero,Nat.cast_one]
      convert hval.1 using 1 <;> ring
    · rw [h₁]
      simp only [shiftedQuad,eval_add,eval_mul,eval_C,eval_X,eval_pow,jlam,
        Nat.cast_one]
      convert hval.2.1 using 1 <;> ring
    · rw [h₂]
      simp only [shiftedQuad,eval_add,eval_mul,eval_C,eval_X,eval_pow,jlam,
        Nat.cast_ofNat]
      convert hval.2.2 using 1 <;> ring

noncomputable def pairK (α : Type*) [DecidableEq α] : Matrix (lev α 2) (lev α 2) ℝ :=
  fun S T => ((S.1 ∩ T.1).card : ℝ)

lemma pairK_incidence (α : Type*) [Fintype α] [DecidableEq α] :
    pairK α = up α 1*(up α 1)ᵀ := by
  ext S T
  have he : (∑ U : lev α 1, up α 1 S U*up α 1 T U) =
      ∑ U : lev α 1, if U.1 ⊆ S.1 ∩ T.1 then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro U _
    simp only [up_apply,Finset.subset_inter_iff]
    split_ifs <;> simp_all
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  change ((S.1 ∩ T.1).card : ℝ) = ∑ U : lev α 1, up α 1 S U*up α 1 T U
  rw [he,sum_lev_ite 1 (fun U : Finset α => U ⊆ S.1 ∩ T.1)]
  have hh : ((Finset.univ : Finset (Finset α)).filter
      (fun U => U.card=1 ∧ U ⊆ S.1 ∩ T.1)) = Finset.powersetCard 1 (S.1 ∩ T.1) := by
    ext U
    simp [Finset.mem_powersetCard,and_comm]
  rw [hh,Finset.card_powersetCard,Nat.choose_one_right]

lemma incidence_const (α : Type*) [Fintype α] [DecidableEq α] :
    up α 1*ones (lev α 1) (lev α 1)*(up α 1)ᵀ =
      (4:ℝ) • ones (lev α 2) (lev α 2) := by
  ext S T
  simp [Matrix.mul_apply,Matrix.transpose_apply,ones,← Finset.sum_mul,incidence_rowsum]
  rw [← Finset.mul_sum,incidence_rowsum]
  norm_num

lemma pairK_square (α : Type*) [Fintype α] [DecidableEq α] :
    pairK α*pairK α = ((Fintype.card α : ℝ)-2) • pairK α+
      (4:ℝ) • ones (lev α 2) (lev α 2) := by
  calc
    pairK α*pairK α = up α 1*((up α 1)ᵀ*up α 1)*(up α 1)ᵀ := by
      rw [pairK_incidence]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [incidence_gram,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.mul_one,incidence_const,← pairK_incidence]

lemma rational_kernel (α : Type*) [Fintype α] [DecidableEq α]
    (hN : 4 ≤ Fintype.card α) (d₀ d₁ : ℝ) :
    aeval (johnson α 2) (gapPoly (Fintype.card α) 1
      (rationalWeights (Fintype.card α) d₀ d₁)) =
    pairKernel α (d₁/((Fintype.card α : ℝ)-2))
      (4*quadCoeff22 (Fintype.card α) d₀ d₁) := by
  rw [rational_poly _ hN,shiftedQuad]
  have hk : johnson α 2+(2:ℝ) • (1 : Matrix (lev α 2) (lev α 2) ℝ)=pairK α := by
    rw [johnson_eq α 1,pairK_incidence]
    norm_num
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one]
  rw [hk]
  simp only [smul_mul_assoc,one_mul,pow_two,pairK_square,smul_add,smul_smul]
  ext S T
  simp [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pairK,pairKernel,
    linCoeff22,ones]
  <;> ring

lemma rational_potential (α : Type*) [Fintype α] [DecidableEq α]
    (hN : 4 ≤ Fintype.card α) (d₀ d₁ : ℝ) :
    gapPotential α 1 (rationalWeights (Fintype.card α) d₀ d₁) =
    pairPotential α (d₁/((Fintype.card α : ℝ)-2))
      (4*quadCoeff22 (Fintype.card α) d₀ d₁) := by
  unfold gapPotential pairPotential
  rw [rational_kernel α hN]

end FiniteJohnson.PairPolynomial
