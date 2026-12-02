import SectorAction
import OrthogonalTransfer

/-! Exact actions in the complete orthogonal coordinates before chain grouping. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks

noncomputable def rawRepr (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 8 ≤ Fintype.card β) : (lev (α ⊕ β) 4 → ℝ) ≃ₗ[ℝ] (SplitLabels α β → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (lev (α ⊕ β) 4 → ℝ)).symm.trans
    ((actualBasis α β (by omega)).repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (SplitLabels α β → ℝ)))


lemma rawRepr_apply (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 8 ≤ Fintype.card β) (x : lev (α ⊕ β) 4 → ℝ) (i : SplitLabels α β) :
    rawRepr α β hβ x i=(fun S => actualBasis α β (by omega) i S) ⬝ᵥx := by
  change (actualBasis α β (by omega)).repr (WithLp.toLp 2 x) i=_
  rw [OrthonormalBasis.repr_apply_apply]
  exact euclidean_inner_eq_dot _ _

lemma rawRepr_reconstruction (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 8 ≤ Fintype.card β) (x : lev (α ⊕ β) 4 → ℝ) (S : lev (α ⊕ β) 4) :
    x S=∑ i, rawRepr α β hβ x i*actualBasis α β (by omega) i S := by
  change x S=∑ i, ((actualBasis α β (by omega)).repr (WithLp.toLp 2 x) i)*actualBasis α β (by omega) i S
  have h := congrArg (fun y : EuclideanSpace ℝ (lev (α ⊕ β) 4) =>
    (WithLp.linearEquiv 2 ℝ (lev (α ⊕ β) 4 → ℝ) y) S)
    ((actualBasis α β (by omega)).sum_repr (WithLp.toLp 2 x))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  change (∑ i, ((actualBasis α β (by omega)).repr (WithLp.toLp 2 x) i)*
    actualBasis α β (by omega) i S)=x S at h
  exact h.symm

theorem rawRepr_matrix_action (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 8 ≤ Fintype.card β) (A : Matrix (lev (α ⊕ β) 4) (lev (α ⊕ β) 4) ℝ)
    (x : lev (α ⊕ β) 4 → ℝ) :
    rawRepr α β hβ (A*ᵥx)=matrixInSplitBasis α β (by omega) A*ᵥrawRepr α β hβ x := by
  have hx : x=∑ j, rawRepr α β hβ x j • (fun S => actualBasis α β (by omega) j S) := by
    funext S
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using rawRepr_reconstruction α β hβ x S
  funext i
  nth_rw 1 [hx]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  change (∑ j, rawRepr α β hβ x j*rawRepr α β hβ (A*ᵥ(fun S => actualBasis α β (by omega) j S)) i)=_
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [rawRepr_apply α β hβ (A*ᵥ(fun S => actualBasis α β (by omega) j S)) i]
  simp only [matrixInSplitBasis,Matrix.mulVec,dotProduct]
  ring

theorem rawRepr_parity_action (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 8 ≤ Fintype.card β) (x : lev (α ⊕ β) 4 → ℝ) (i : SplitLabels α β) :
    rawRepr α β hβ (signApply leftParity x) i=(-1:ℝ)^i.1.val*rawRepr α β hβ x i := by
  rw [rawRepr_apply,rawRepr_apply]
  simp only [dotProduct,signApply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  calc
    _ = (leftParity S*actualBasis α β (by omega) i S)*x S := by ring
    _ = _ := by rw [parity_on_basis]; ring

end FiniteJohnson.Occupancy
