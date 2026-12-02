import TensorCoordinates
import LadderAction

/-! Exact operator convolution on a single occupancy sector. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting

noncomputable def sectorFunction (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β]
    (p : Fin (min (Fintype.card α) 4+1)) (u : lev α p.val → ℝ) (v : lev β (4-p.val) → ℝ) :
    lev (α ⊕ β) 4 → ℝ := fun S =>
  let f : ∀ q : Fin (min (Fintype.card α) 4+1), (lev α q.val × lev β (4-q.val)) → ℝ :=
    Pi.single p (fun x => u x.1*v x.2)
  Sigma.uncurry f (splitEquiv α β 4 S)

theorem sectorFunction_same (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β]
    (p : Fin (min (Fintype.card α) 4+1)) (u : lev α p.val → ℝ) (v : lev β (4-p.val) → ℝ)
    (x : lev α p.val × lev β (4-p.val)) :
    sectorFunction α β p u v (joinSplit 4 ⟨p,x⟩)=u x.1*v x.2 := by
  unfold sectorFunction
  rw [splitEquiv_join]
  simp [Sigma.uncurry]

theorem sectorFunction_other (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β]
    (p q : Fin (min (Fintype.card α) 4+1)) (hpq : p ≠ q)
    (u : lev α p.val → ℝ) (v : lev β (4-p.val) → ℝ) (x : lev α q.val × lev β (4-q.val)) :
    sectorFunction α β p u v (joinSplit 4 ⟨q,x⟩)=0 := by
  unfold sectorFunction
  rw [splitEquiv_join]
  simp [Sigma.uncurry,Pi.single_apply,hpq,Ne.symm hpq]

theorem sector_sum (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : Fin (min (Fintype.card α) 4+1)) (u : lev α p.val → ℝ) (v : lev β (4-p.val) → ℝ)
    (f : lev (α ⊕ β) 4 → ℝ) :
    (∑ S, sectorFunction α β p u v S*f S)=
      ∑ U : lev α p.val, ∑ V : lev β (4-p.val), (u U*v V)*f (joinSplit 4 ⟨p,U,V⟩) := by
  rw [← Equiv.sum_comp (splitEquiv α β 4).symm
    (fun S => sectorFunction α β p u v S*f S)]
  change (∑ z : SplitLevel α β 4, sectorFunction α β p u v (joinSplit 4 z)*f (joinSplit 4 z))=_
  rw [Fintype.sum_sigma,Fintype.sum_eq_single p]
  · simp only [sectorFunction_same,Fintype.sum_prod_type]
  · intro q hq
    apply Finset.sum_eq_zero
    intro x _
    rw [sectorFunction_other α β p q (Ne.symm hq)]
    ring

theorem actualBasis_sector (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p : Fin (min (Fintype.card α) 4+1))
    (i : LevelLabels α p.val × LevelLabels β (4-p.val)) :
    (fun S => actualBasis α β hβ ⟨p,i⟩ S)=sectorFunction α β p
      (fun S => labelVector α p.val i.1 S) (fun T => labelVector β (4-p.val) i.2 T) := by
  funext S
  obtain ⟨z,rfl⟩ := (joinSplit_bijective (α := α) (β := β) 4).surjective S
  rcases z with ⟨q,x⟩
  rw [actualBasis_joinSplit]
  by_cases hpq : p=q
  · subst q
    rw [splitBasis_same,sectorFunction_same]
    simp [sectorBasis,productBasis_apply,productVector,levelBasis_apply,PiLp.toLp_apply]
  · rw [splitBasis_other α β hβ p q hpq,sectorFunction_other α β p q hpq]

theorem matrix_sector_convolution (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (lev (α ⊕ β) 4) (lev (α ⊕ β) 4) ℝ)
    (p : Fin (min (Fintype.card α) 4+1)) (u : lev α p.val → ℝ) (v : lev β (4-p.val) → ℝ)
    (S : lev (α ⊕ β) 4) :
    (A*ᵥsectorFunction α β p u v) S=
      ∑ U : lev α p.val, ∑ V : lev β (4-p.val), A S (joinSplit 4 ⟨p,U,V⟩)*(u U*v V) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (splitEquiv α β 4).symm
    (fun T => A S T*sectorFunction α β p u v T)]
  change (∑ z : SplitLevel α β 4, A S (joinSplit 4 z)*sectorFunction α β p u v (joinSplit 4 z))=_
  rw [Fintype.sum_sigma,Fintype.sum_eq_single p]
  · simp only [sectorFunction_same,Fintype.sum_prod_type]
  · intro q hq
    apply Finset.sum_eq_zero
    intro x _
    rw [sectorFunction_other α β p q (Ne.symm hq)]
    ring

lemma product_kernel_sum {α β γ δ : Type} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (B : Matrix β δ ℝ) (u : γ → ℝ) (v : δ → ℝ) (S : α) (T : β) :
    (∑ U, ∑ V, (A S U*B T V)*(u U*v V))=(A*ᵥu) S*(B*ᵥv) T := by
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro V _
  ring

lemma product_dot_sum {α β : Type} [Fintype α] [Fintype β]
    (u w : α → ℝ) (v z : β → ℝ) :
    (∑ S, ∑ T, (u S*v T)*(w S*z T))=(u ⬝ᵥ w)*(v ⬝ᵥ z) :=
  product_kernel_sum (fun (_ : Unit) S => u S) (fun (_ : Unit) T => v T) w z () ()

noncomputable def matrixInSplitBasis (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (A : Matrix (lev (α ⊕ β) 4) (lev (α ⊕ β) 4) ℝ) :
    Matrix (SplitLabels α β) (SplitLabels α β) ℝ := fun i j =>
  (fun S => actualBasis α β hβ i S) ⬝ᵥ(A*ᵥfun T => actualBasis α β hβ j T)

theorem matrixInSplitBasis_entry (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (A : Matrix (lev (α ⊕ β) 4) (lev (α ⊕ β) 4) ℝ)
    (p q : Fin (min (Fintype.card α) 4+1))
    (i : LevelLabels α p.val × LevelLabels β (4-p.val))
    (j : LevelLabels α q.val × LevelLabels β (4-q.val)) :
    matrixInSplitBasis α β hβ A ⟨p,i⟩ ⟨q,j⟩=
      ∑ S : lev α p.val, ∑ T : lev β (4-p.val),
        (labelVector α p.val i.1 S*labelVector β (4-p.val) i.2 T)*
          (∑ U : lev α q.val, ∑ V : lev β (4-q.val),
            A (joinSplit 4 ⟨p,S,T⟩) (joinSplit 4 ⟨q,U,V⟩)*
              (labelVector α q.val j.1 U*labelVector β (4-q.val) j.2 V)) := by
  unfold matrixInSplitBasis
  rw [actualBasis_sector α β hβ p i,actualBasis_sector α β hβ q j]
  rw [dotProduct,sector_sum]
  simp only [matrix_sector_convolution]

theorem matrixInSplitBasis_symmetric (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (A : Matrix (lev (α ⊕ β) 4) (lev (α ⊕ β) 4) ℝ) (hA : A.IsSymm) :
    (matrixInSplitBasis α β hβ A).IsSymm := by
  change (matrixInSplitBasis α β hβ A)ᵀ=matrixInSplitBasis α β hβ A
  ext i j
  exact hA.dotProduct_mulVec_comm

theorem johnson_sector_same (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : Fin (min (Fintype.card α) 4+1)) (u : lev α p.val → ℝ) (v : lev β (4-p.val) → ℝ)
    (S : lev α p.val) (T : lev β (4-p.val)) :
    (johnson (α ⊕ β) 4*ᵥsectorFunction α β p u v) (joinSplit 4 ⟨p,S,T⟩)=
      (johnson α p.val*ᵥu) S*v T+u S*(johnson β (4-p.val)*ᵥv) T := by
  rw [matrix_sector_convolution]
  have hp : p.val+(4-p.val)=4 := by
    have h := p.isLt
    have hm := min_le_right (Fintype.card α) 4
    omega
  have hentry : ∀ U : lev α p.val, ∀ V : lev β (4-p.val),
      johnson (α ⊕ β) 4 (joinSplit 4 ⟨p,S,T⟩) (joinSplit 4 ⟨p,U,V⟩)=
        johnson α p.val S U*(1:Matrix (lev β (4-p.val)) (lev β (4-p.val)) ℝ) T V+
        (1:Matrix (lev α p.val) (lev α p.val) ℝ) S U*johnson β (4-p.val) T V := by
    intro U V
    change johnson (α ⊕ β) 4 (join4 hp S T) (join4 hp U V)=_
    simpa only [Matrix.one_apply] using johnson_same_level hp S U T V
  simp only [hentry,add_mul,Finset.sum_add_distrib]
  rw [product_kernel_sum,product_kernel_sum,Matrix.one_mulVec,Matrix.one_mulVec]

end FiniteJohnson.Occupancy
