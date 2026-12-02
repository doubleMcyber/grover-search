import CompleteJohnson
import ChainCoordinates

/-! Distinct primitive pairs have zero compressed Johnson coefficient. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting

def splitTag (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (z : SplitLabels α β) : PrimitiveTag α × PrimitiveTag β :=
  (levelTag α z.1.val z.2.1,levelTag β (4-z.1.val) z.2.2)

lemma johnson_matrix_symmetric (α : Type) [Fintype α] [DecidableEq α] (r : ℕ) :
    (johnson α r).IsSymm := by
  change (johnson α r)ᵀ=johnson α r
  ext S T
  simp only [Matrix.transpose_apply,johnson_apply,Finset.inter_comm]

theorem compressed_adjacent_zero_of_tags (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p : Fin 4) (hp : p.val+1 ≤ Fintype.card α)
    (i : LevelLabels α (p.val+1)) (j : LevelLabels β (4-(p.val+1)))
    (k : LevelLabels α p.val) (l : LevelLabels β (4-p.val))
    (htag : splitTag α β ⟨⟨p.val+1,by have h := p.isLt; omega⟩,i,j⟩ ≠
      splitTag α β ⟨⟨p.val,by have h := p.isLt; omega⟩,k,l⟩) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4)
      ⟨⟨p.val+1,by have h := p.isLt; omega⟩,i,j⟩
      ⟨⟨p.val,by have h := p.isLt; omega⟩,k,l⟩=0 := by
  classical
  rw [compressed_johnson_adjacent α β hβ p hp]
  by_cases hq : levelTag α (p.val+1) i=levelTag α p.val k
  · by_cases hc : levelTag β (4-p.val) l=levelTag β (4-(p.val+1)) j
    · exact (htag (Prod.ext hq hc.symm)).elim
    · simp [hc]
  · simp [hq]

theorem compressed_johnson_distinct_tags (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p q : Fin (min (Fintype.card α) 4+1))
    (i : LevelLabels α p.val × LevelLabels β (4-p.val))
    (j : LevelLabels α q.val × LevelLabels β (4-q.val))
    (htag : splitTag α β ⟨p,i⟩ ≠ splitTag α β ⟨q,j⟩) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) ⟨p,i⟩ ⟨q,j⟩=0 := by
  classical
  by_cases heq : p=q
  · subst q
    have hij : i ≠ j := by intro h; subst j; exact htag rfl
    rw [compressed_johnson_same]
    simp only [hij,ite_false,mul_zero]
  · rcases p with ⟨p,hp⟩
    rcases q with ⟨q,hq⟩
    have hp4 : p ≤ 4 := (Nat.le_of_lt_succ hp).trans (min_le_right _ _)
    have hq4 : q ≤ 4 := (Nat.le_of_lt_succ hq).trans (min_le_right _ _)
    have hps : p ≤ Fintype.card α := (Nat.le_of_lt_succ hp).trans (min_le_left _ _)
    have hqs : q ≤ Fintype.card α := (Nat.le_of_lt_succ hq).trans (min_le_left _ _)
    by_cases hqp : q+1=p
    · subst p
      exact compressed_adjacent_zero_of_tags α β hβ ⟨q,by omega⟩ hps i.1 i.2 j.1 j.2 htag
    · by_cases hpq : p+1=q
      · subst q
        have hs : (matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4))ᵀ=
          matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) :=
            matrixInSplitBasis_symmetric α β hβ _ (johnson_matrix_symmetric (α ⊕ β) 4)
        have he := congrArg (fun M => M ⟨⟨p+1,hq⟩,j⟩ ⟨⟨p,hp⟩,i⟩) hs
        change matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) ⟨⟨p,hp⟩,i⟩ ⟨⟨p+1,hq⟩,j⟩=_ at he
        rw [he]
        exact compressed_adjacent_zero_of_tags α β hβ ⟨p,by omega⟩ hqs j.1 j.2 i.1 i.2 (Ne.symm htag)
      · apply compressed_johnson_nonadjacent
        change p+1 < q ∨ q+1 < p
        have hpneq : p ≠ q := by intro h; apply heq; apply Fin.ext; exact h
        omega

end FiniteJohnson.Occupancy
