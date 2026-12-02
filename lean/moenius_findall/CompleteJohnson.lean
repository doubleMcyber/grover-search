import AdjacentGram

/-! All entries in a complete pair of adjacent occupancy sectors. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting

set_option backward.isDefEq.respectTransparency false in
theorem compressed_johnson_adjacent (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p : Fin 4) (hp : p.val+1 ≤ Fintype.card α)
    (i : LevelLabels α (p.val+1)) (j : LevelLabels β (4-(p.val+1)))
    (k : LevelLabels α p.val) (l : LevelLabels β (4-p.val)) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4)
      ⟨⟨p.val+1,by have h := p.isLt; omega⟩,i,j⟩
      ⟨⟨p.val,by have h := p.isLt; omega⟩,k,l⟩=
      (upEdge (Fintype.card α) p.val k.1.val*
        (if levelTag α (p.val+1) i=levelTag α p.val k then 1 else 0))*
      (upEdge (Fintype.card β) (3-p.val) j.1.val*
        (if levelTag β (4-p.val) l=levelTag β (4-(p.val+1)) j then 1 else 0)) := by
  classical
  rw [matrixInSplitBasis_entry]
  fin_cases p <;>
    exact joined_adjacent_complete α β _ _ (by decide) hp (by omega) i j k l

end FiniteJohnson.Occupancy
