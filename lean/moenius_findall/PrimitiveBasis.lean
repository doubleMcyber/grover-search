import PrimitiveLifting

/-! Primitive spaces and their actual finite-dimensional orthonormal bases. -/

open scoped Matrix
namespace FiniteJohnson.PrimitiveLifting
open GroverParallel PairGram

noncomputable def primitiveSpace (α : Type) [Fintype α] [DecidableEq α] (a : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (lev α a)) :=
  LinearMap.ker (L (up α) a).toEuclideanLin

noncomputable def primitiveBasis (α : Type) [Fintype α] [DecidableEq α] (a : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (primitiveSpace α a))) ℝ (primitiveSpace α a) :=
  stdOrthonormalBasis ℝ (primitiveSpace α a)

noncomputable def primitiveVector (α : Type) [Fintype α] [DecidableEq α] (a : ℕ)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) : lev α a → ℝ :=
  fun S => ((primitiveBasis α a i : primitiveSpace α a) : EuclideanSpace ℝ (lev α a)) S

theorem primitiveVector_ker (α : Type) [Fintype α] [DecidableEq α] (a : ℕ)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    L (up α) a*ᵥprimitiveVector α a i=0 := by
  have h : (L (up α) a).toEuclideanLin
      ((primitiveBasis α a i : primitiveSpace α a) : EuclideanSpace ℝ (lev α a))=0 :=
    (primitiveBasis α a i).property
  have hh := congrArg (WithLp.ofLp : EuclideanSpace ℝ (lev α a) → (lev α a → ℝ)) h
  change L (up α) a*ᵥprimitiveVector α a i=0 at hh
  exact hh

theorem primitiveVector_inner (α : Type) [Fintype α] [DecidableEq α] (a : ℕ)
    (i j : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    primitiveVector α a i ⬝ᵥ primitiveVector α a j=if i=j then 1 else 0 := by
  classical
  have h := orthonormal_iff_ite.mp (primitiveBasis α a).orthonormal i j
  change inner ℝ
    ((primitiveBasis α a i : primitiveSpace α a) : EuclideanSpace ℝ (lev α a))
    ((primitiveBasis α a j : primitiveSpace α a) : EuclideanSpace ℝ (lev α a))=_ at h
  simpa [PiLp.inner_apply,primitiveVector,dotProduct,mul_comm] using h

lemma rank_eq_range_euclidean {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.rank=Module.finrank ℝ (LinearMap.range A.toEuclideanLin) := by
  exact A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis

theorem primitive_dimension_balance (α : Type) [Fintype α] [DecidableEq α] (a : ℕ) :
    (L (up α) a).rank+Module.finrank ℝ (primitiveSpace α a)=(Fintype.card α).choose a := by
  have h := LinearMap.finrank_range_add_finrank_ker (L (up α) a).toEuclideanLin
  rw [← rank_eq_range_euclidean] at h
  simp only [finrank_euclideanSpace,Fintype.card_finset_len] at h
  convert h using 1 <;> rfl

theorem up_full_rank (α : Type) [Fintype α] [DecidableEq α] (a : ℕ)
    (ha : 2*a < Fintype.card α) : (up α a).rank=(Fintype.card α).choose a := by
  have hinj := up_injective (up α) (Fintype.card α) (johnson_chain_comm α) a (by exact_mod_cast ha)
  rw [Matrix.rank,LinearMap.finrank_range_of_inj hinj,Module.finrank_pi]
  exact Fintype.card_finset_len a

theorem primitive_dimension_zero (α : Type) [Fintype α] [DecidableEq α] :
    Module.finrank ℝ (primitiveSpace α 0)=1 := by
  have h := primitive_dimension_balance α 0
  simpa [L] using h

theorem primitive_dimension_succ (α : Type) [Fintype α] [DecidableEq α] (a : ℕ)
    (ha : 2*(a+1) ≤ Fintype.card α) :
    Module.finrank ℝ (primitiveSpace α (a+1))=
      (Fintype.card α).choose (a+1)-(Fintype.card α).choose a := by
  have hr : (L (up α) (a+1)).rank=(Fintype.card α).choose a := by
    change (up α a*(up α a)ᵀ).rank=_
    rw [Matrix.rank_self_mul_transpose,up_full_rank α a (by omega)]
  have h := primitive_dimension_balance α (a+1)
  rw [hr] at h
  omega

end FiniteJohnson.PrimitiveLifting
