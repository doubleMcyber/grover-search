import ChainAdjacent
import ChainRealization

/-! The exact Johnson action on the complete grouped subset coordinates. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks

lemma compressed_nonadjacent (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (i j : SplitLabels α β)
    (hgap : i.1.val+1 < j.1.val ∨ j.1.val+1 < i.1.val) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) i j=0 := by
  rcases i with ⟨p,i⟩
  rcases j with ⟨q,j⟩
  exact compressed_johnson_nonadjacent α β hβ p q hgap i j

lemma chain_johnson_nonadjacent (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (z : Blocks α β)
    (t u : Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1))
    (hgap : t.val+1 < u.val ∨ u.val+1 < t.val) :
    matrixInSplitBasis α β (Nat.le_trans (by decide : 4 ≤ 8) hβ) (johnson (α ⊕ β) 4)
      (chainEquiv α β hα hβ ⟨z,t⟩) (chainEquiv α β hα hβ ⟨z,u⟩)=0 := by
  apply compressed_nonadjacent
  change blockA α β z+t.val+1 < blockA α β z+u.val ∨
    blockA α β z+u.val+1 < blockA α β z+t.val
  omega

lemma finiteJacobi_symmetric (N s a b : ℕ) : (finiteJacobi N s a b).IsSymm := by
  change (finiteJacobi N s a b)ᵀ=finiteJacobi N s a b
  ext i j
  change (N:ℝ)*normalizedJacobi N s a b j i=(N:ℝ)*normalizedJacobi N s a b i j
  exact congrArg (fun r : ℝ => (N:ℝ)*r)
    (congrArg (fun M => M i j) (normalizedJacobi_symmetric N s a b))

lemma finiteJacobi_nonadjacent (N s a b : ℕ)
    (t u : Fin (blockLength s 3 a b+1)) (hgap : t.val+1 < u.val ∨ u.val+1 < t.val) :
    finiteJacobi N s a b t u=0 := by
  have hne : t ≠ u := by intro h; subst u; omega
  have hadj : ¬(t.val+1=u.val ∨ u.val+1=t.val) := by omega
  simp only [finiteJacobi,Matrix.smul_apply,smul_eq_mul,normalizedJacobi,hne,hadj,ite_false,mul_zero]

theorem chain_johnson_same (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (z : Blocks α β)
    (t u : Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1)) :
    matrixInSplitBasis α β (Nat.le_trans (by decide : 4 ≤ 8) hβ) (johnson (α ⊕ β) 4)
      (chainEquiv α β hα hβ ⟨z,t⟩) (chainEquiv α β hα hβ ⟨z,u⟩)=
      finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α) (blockA α β z) (blockB α β z) t u := by
  by_cases heq : t=u
  · subst u
    exact chain_johnson_diagonal α β hα hβ z t
  · by_cases htu : t.val+1=u.val
    · have ht : t.val < blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z) := by
        have h := u.isLt
        omega
      have hu : u=⟨t.val+1,Nat.succ_lt_succ ht⟩ := Fin.ext htu.symm
      rw [hu]
      exact chain_johnson_upper α β hα hβ z t.val ht
    · by_cases hut : u.val+1=t.val
      · have hu : u.val < blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z) := by
          have h := t.isLt
          omega
        have ht : t=⟨u.val+1,Nat.succ_lt_succ hu⟩ := Fin.ext hut.symm
        have hs : (matrixInSplitBasis α β (Nat.le_trans (by decide : 4 ≤ 8) hβ) (johnson (α ⊕ β) 4))ᵀ=
            matrixInSplitBasis α β (Nat.le_trans (by decide : 4 ≤ 8) hβ) (johnson (α ⊕ β) 4) :=
          matrixInSplitBasis_symmetric α β (Nat.le_trans (by decide : 4 ≤ 8) hβ) _ (johnson_matrix_symmetric (α ⊕ β) 4)
        calc
          _ = matrixInSplitBasis α β (Nat.le_trans (by decide : 4 ≤ 8) hβ) (johnson (α ⊕ β) 4)
              (chainEquiv α β hα hβ ⟨z,u⟩) (chainEquiv α β hα hβ ⟨z,t⟩) :=
            congrArg (fun M => M (chainEquiv α β hα hβ ⟨z,u⟩) (chainEquiv α β hα hβ ⟨z,t⟩)) hs
          _ = finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α) (blockA α β z) (blockB α β z) u t := by
            simpa only [ht] using chain_johnson_upper α β hα hβ z u.val hu
          _ = _ := congrArg (fun M => M t u)
            (finiteJacobi_symmetric (Fintype.card α+Fintype.card β) (Fintype.card α) (blockA α β z) (blockB α β z))
      · have hneq : t.val ≠ u.val := by intro h; exact heq (Fin.ext h)
        have hgap : t.val+1 < u.val ∨ u.val+1 < t.val := by omega
        rw [chain_johnson_nonadjacent α β hα hβ z t u hgap,finiteJacobi_nonadjacent _ _ _ _ t u hgap]

theorem chain_johnson_action (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β)
    (x : lev (α ⊕ β) 4 → ℝ) (z : Blocks α β) :
    chainCoordinates α β hα hβ (johnson (α ⊕ β) 4*ᵥx) z=
      finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α)
        (blockA α β z) (blockB α β z)*ᵥchainCoordinates α β hα hβ x z := by
  funext t
  rw [chainCoordinates_matrix_action,Fintype.sum_eq_single z]
  · simp only [chain_johnson_same]
    rfl
  · intro w hw
    apply Finset.sum_eq_zero
    intro u _
    rw [chain_johnson_distinct α β hα hβ z w (Ne.symm hw)]
    exact zero_mul _

theorem grouped_johnson_action44 : GroupedJohnsonAction44 := by
  intro α β _ _ _ _ hα hβ x z
  exact chain_johnson_action α β hα hβ x z

end FiniteJohnson.Occupancy
