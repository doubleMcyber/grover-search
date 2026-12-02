import FiniteJacobi
import PrimitiveLifting

/-! Exact quadratic transfer once the finite coordinate actions are known. -/

open scoped Matrix Polynomial
namespace FiniteJohnson.FourBlocks
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation Polynomial

theorem coordinates_inner {ι β : Type} [Fintype ι] [Fintype β]
    {κ : β → Type} [∀ b, Fintype (κ b)]
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ b, κ b → ℝ))
    (hC : ∀ x, (∑ b, energy (C x b))=energy x) (x y : ι → ℝ) :
    x ⬝ᵥ y=∑ b, C x b ⬝ᵥ C y b := by
  have h := hC (x+y)
  rw [map_add] at h
  change (∑ b, energy (C x b+C y b))=energy (x+y) at h
  simp only [energy_add,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [hC x,hC y] at h
  linarith

lemma qform_eq_inner {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    qform A x=x ⬝ᵥ(A*ᵥx) := by
  simp only [qform,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem qform_coordinates {ι β : Type} [Fintype ι] [Fintype β]
    {κ : β → Type} [∀ b, Fintype (κ b)]
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ b, κ b → ℝ))
    (hC : ∀ x, (∑ b, energy (C x b))=energy x)
    (A : Matrix ι ι ℝ) (J : ∀ b, Matrix (κ b) (κ b) ℝ)
    (hJ : ∀ x b, C (A*ᵥx) b=J b*ᵥC x b) (x : ι → ℝ) :
    qform A x=∑ b, qform (J b) (C x b) := by
  rw [qform_eq_inner,coordinates_inner C hC]
  apply Finset.sum_congr rfl
  intro b _
  rw [hJ,qform_eq_inner]

theorem coordinates_polynomial {ι β : Type} [Fintype ι] [DecidableEq ι]
    {κ : β → Type} [∀ b, Fintype (κ b)] [∀ b, DecidableEq (κ b)]
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ b, κ b → ℝ))
    (A : Matrix ι ι ℝ) (J : ∀ b, Matrix (κ b) (κ b) ℝ)
    (hJ : ∀ x b, C (A*ᵥx) b=J b*ᵥC x b) (q : ℝ[X]) (x : ι → ℝ) (b : β) :
    C (aeval A q*ᵥx) b=aeval (J b) q*ᵥC x b := by
  have hpow : ∀ n : ℕ, ∀ x b, C (A^n*ᵥx) b=J b^n*ᵥC x b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x b
      rw [pow_succ',← Matrix.mulVec_mulVec,hJ,ih,Matrix.mulVec_mulVec,← pow_succ']
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Matrix.add_mulVec,Pi.add_apply,hp,hq]
  | monomial n c =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      Matrix.smul_mulVec,map_smul,Pi.smul_apply,hpow]

def signApply {ι : Type} (σ : ι → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => σ i*x i

lemma parity_qform_difference {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (σ : ι → ℝ) (x : ι → ℝ) :
    qform (fun i j => A i j-σ i*A i j*σ j) x=qform A x-qform A (signApply σ x) := by
  simp only [qform,signApply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma shifted_parity_entry (a i j : ℕ) (y : ℝ) :
    y-(-1:ℝ)^(a+i)*y*(-1:ℝ)^(a+j)=if (i+j) % 2=1 then 2*y else 0 := by
  have hs : (-1:ℝ)^a*(-1:ℝ)^a=1 := by
    rcases neg_one_pow_eq_or ℝ a with h | h <;> rw [h] <;> norm_num
  have hp : (-1:ℝ)^(a+i)*(-1:ℝ)^(a+j)=(-1:ℝ)^(i+j) := by
    simp only [pow_add]
    calc
      _ = ((-1:ℝ)^a*(-1:ℝ)^a)*((-1:ℝ)^i*(-1:ℝ)^j) := by ring
      _ = _ := by rw [hs]; ring
  have he : (-1:ℝ)^(a+i)*y*(-1:ℝ)^(a+j)=y*(-1:ℝ)^(i+j) := by
    calc
      _ = y*((-1:ℝ)^(a+i)*(-1:ℝ)^(a+j)) := by ring
      _ = _ := by rw [hp]
  rw [he,neg_one_pow_eq_pow_mod_two]
  by_cases h : (i+j) % 2=1
  · simp [h] <;> ring
  · have hz : (i+j) % 2=0 := by omega
    simp [h,hz]

/-- No spanning or asymptotic premise is hidden here. The two finite action
identities are the explicit remaining input to this transfer. -/
theorem parity_form_of_actions {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (N s : ℕ) (a b : β → ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N)
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ z, Fin (blockLength s 3 (a z) (b z)+1) → ℝ))
    (hC : ∀ x, (∑ z, energy (C x z))=energy x)
    (A : Matrix ι ι ℝ) (σ : ι → ℝ)
    (hJ : ∀ x z, C (A*ᵥx) z=finiteJacobi N s (a z) (b z)*ᵥC x z)
    (hD : ∀ x z i, C (signApply σ x) z i=(-1:ℝ)^(a z+i.val)*C x z i) (x : ι → ℝ) :
    qform (fun i j => aeval A (gapPoly N 3 c) i j-
      σ i*aeval A (gapPoly N 3 c) i j*σ j) x=
      ∑ z, qform (parityBlock s (a z) (b z) c (1/(N:ℝ))) (C x z) := by
  have hG : ∀ x z, C (aeval A (gapPoly N 3 c)*ᵥx) z=finitePotential N s (a z) (b z) c*ᵥC x z :=
    coordinates_polynomial C A (fun z => finiteJacobi N s (a z) (b z)) hJ (gapPoly N 3 c)
  rw [parity_qform_difference,qform_coordinates C hC _ _ hG,qform_coordinates C hC _ _ hG,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hd : C (signApply σ x) z=signApply (fun i => (-1:ℝ)^(a z+i.val)) (C x z) := by
    funext i
    exact hD x z i
  rw [hd,← parity_qform_difference]
  apply congrArg (fun M => qform M (C x z))
  funext i j
  rw [shifted_parity_entry,canonical_parity_exact N s (a z) (b z) c hN]

end FiniteJohnson.FourBlocks
