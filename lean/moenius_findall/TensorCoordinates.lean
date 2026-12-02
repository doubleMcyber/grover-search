import Occupancy

/-! Complete orthogonal coordinates for the split subset space. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting

noncomputable def productVector {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    (A : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (B : OrthonormalBasis κ ℝ (EuclideanSpace ℝ β))
    (z : ι × κ) : EuclideanSpace ℝ (α × β) :=
  WithLp.toLp 2 (fun x => A z.1 x.1*B z.2 x.2)

lemma euclidean_inner_eq_dot {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y=(fun i => x i) ⬝ᵥ (fun i => y i) := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

lemma productVector_inner {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    (A : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (B : OrthonormalBasis κ ℝ (EuclideanSpace ℝ β))
    (i j : ι × κ) : inner ℝ (productVector A B i) (productVector A B j)=
      inner ℝ (A i.1) (A j.1)*inner ℝ (B i.2) (B j.2) := by
  simp only [productVector,inner_toLp_real,euclidean_inner_eq_dot,dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem productVector_orthonormal {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    (A : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (B : OrthonormalBasis κ ℝ (EuclideanSpace ℝ β)) :
    Orthonormal ℝ (productVector A B) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [productVector_inner,orthonormal_iff_ite.mp A.orthonormal,orthonormal_iff_ite.mp B.orthonormal]
  by_cases hij : i=j <;> by_cases hkl : k=l <;> simp [hij,hkl]

noncomputable def productBasis {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    (A : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (B : OrthonormalBasis κ ℝ (EuclideanSpace ℝ β)) :
    OrthonormalBasis (ι × κ) ℝ (EuclideanSpace ℝ (α × β)) := by
  have hA : Fintype.card ι=Fintype.card α := by
    simpa only [finrank_euclideanSpace] using (Module.finrank_eq_card_basis A.toBasis).symm
  have hB : Fintype.card κ=Fintype.card β := by
    simpa only [finrank_euclideanSpace] using (Module.finrank_eq_card_basis B.toBasis).symm
  exact OrthonormalBasis.mk (productVector_orthonormal A B)
    ((productVector_orthonormal A B).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_prod,finrank_euclideanSpace,hA,hB])).ge

@[simp] theorem productBasis_apply {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
    (A : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (B : OrthonormalBasis κ ℝ (EuclideanSpace ℝ β))
    (i : ι × κ) : productBasis A B i=productVector A B i := by simp [productBasis]

abbrev SplitLabels (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :=
  Σ p : Fin (min (Fintype.card α) 4+1), LevelLabels α p.val × LevelLabels β (4-p.val)

noncomputable def sectorBasis (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p : Fin (min (Fintype.card α) 4+1)) :
    OrthonormalBasis (LevelLabels α p.val × LevelLabels β (4-p.val)) ℝ
      (EuclideanSpace ℝ (lev α p.val × lev β (4-p.val))) :=
  productBasis (levelBasis α p.val (by
    have hp := p.isLt
    have hm := min_le_left (Fintype.card α) 4
    omega))
    (levelBasis β (4-p.val) (by omega))

noncomputable def splitBasis (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) :
    OrthonormalBasis (SplitLabels α β) ℝ (EuclideanSpace ℝ (SplitLevel α β 4)) :=
  (Pi.orthonormalBasis (sectorBasis α β hβ)).map
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (p : Fin (min (Fintype.card α) 4+1))
      (_ : lev α p.val × lev β (4-p.val)) => ℝ)).symm

noncomputable def actualBasis (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) : OrthonormalBasis (SplitLabels α β) ℝ (EuclideanSpace ℝ (lev (α ⊕ β) 4)) :=
  (splitBasis α β hβ).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (splitEquiv α β 4).symm)

theorem actualBasis_joinSplit (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (i : SplitLabels α β) (z : SplitLevel α β 4) :
    actualBasis α β hβ i (joinSplit 4 z)=splitBasis α β hβ i z := by
  simp [actualBasis,OrthonormalBasis.map_apply,LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft']

theorem splitBasis_same (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p : Fin (min (Fintype.card α) 4+1))
    (i : LevelLabels α p.val × LevelLabels β (4-p.val)) (x : lev α p.val × lev β (4-p.val)) :
    splitBasis α β hβ ⟨p,i⟩ ⟨p,x⟩=sectorBasis α β hβ p i x := by
  simp [splitBasis,OrthonormalBasis.map_apply,Pi.orthonormalBasis_apply,
    LinearIsometryEquiv.piLpCurry_symm_apply,Sigma.uncurry,Pi.single_apply]

theorem splitBasis_other (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p q : Fin (min (Fintype.card α) 4+1)) (hpq : p ≠ q)
    (i : LevelLabels α p.val × LevelLabels β (4-p.val)) (x : lev α q.val × lev β (4-q.val)) :
    splitBasis α β hβ ⟨p,i⟩ ⟨q,x⟩=0 := by
  simp [splitBasis,OrthonormalBasis.map_apply,Pi.orthonormalBasis_apply,
    LinearIsometryEquiv.piLpCurry_symm_apply,Sigma.uncurry,Pi.single_apply,hpq,Ne.symm hpq]

def leftParity {α β : Type} [DecidableEq α] [DecidableEq β] (S : lev (α ⊕ β) 4) : ℝ :=
  (-1:ℝ)^S.1.toLeft.card

lemma leftParity_joinSplit {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (z : SplitLevel α β 4) : leftParity (joinSplit 4 z)=(-1:ℝ)^z.1.val := by
  simp only [leftParity,joinSplit,Finset.toLeft_disjSum,z.2.1.2]

/-- The actual queried parity acts diagonally in the complete tensor basis. -/
theorem parity_on_basis (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (i : SplitLabels α β) (S : lev (α ⊕ β) 4) :
    leftParity S*actualBasis α β hβ i S=(-1:ℝ)^i.1.val*actualBasis α β hβ i S := by
  obtain ⟨z,rfl⟩ := (joinSplit_bijective (α := α) (β := β) 4).surjective S
  rcases i with ⟨p,i⟩
  rcases z with ⟨q,x⟩
  rw [leftParity_joinSplit,actualBasis_joinSplit]
  by_cases hpq : p=q
  · subst q
    rfl
  · rw [splitBasis_other α β hβ p q hpq i x]
    ring

/-- Exact completeness, without an assumption about the subset-space span. -/
theorem actualBasis_energy (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (x : lev (α ⊕ β) 4 → ℝ) :
    ∑ i, ((actualBasis α β hβ).repr (WithLp.toLp 2 x) i)^2=energy x := by
  have h := (actualBasis α β hβ).repr.norm_map (WithLp.toLp 2 x)
  have hsq := congrArg (fun r : ℝ => r^2) h
  simpa only [EuclideanSpace.real_norm_sq_eq,PiLp.toLp_apply,energy] using hsq

end FiniteJohnson.Occupancy
