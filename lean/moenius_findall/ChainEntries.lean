import OffBlock
import JacobiCoefficients

/-! Cross-Gram entries after the complete chain reindexing. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks

def blockTag (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (z : Blocks α β) : PrimitiveTag α × PrimitiveTag β :=
  (⟨blockA α β z,z.2.1⟩,⟨blockB α β z,z.2.2⟩)

def blockKey (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (z : Blocks α β) : ℕ × ℕ × ℕ × ℕ :=
  (blockA α β z,blockB α β z,z.2.1.val,z.2.2.val)

lemma blockKey_injective (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Function.Injective (blockKey α β) := by
  rintro ⟨⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,h2a,hab⟩,⟨i,hi⟩,⟨j,hj⟩⟩
    ⟨⟨⟨⟨a',ha'⟩,⟨b',hb'⟩⟩,h2a',hab'⟩,⟨i',hi'⟩,⟨j',hj'⟩⟩ h
  change (a,b,i,j)=(a',b',i',j') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  rfl

lemma blockTag_injective (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Function.Injective (blockTag α β) := by
  intro z w h
  apply blockKey_injective α β
  exact congrArg (fun p : PrimitiveTag α × PrimitiveTag β => (p.1.1,p.2.1,p.1.2.val,p.2.2.val)) h

lemma compressed_diagonal (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (i : SplitLabels α β) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) i i=
      e (Fintype.card α:ℝ) i.1.val i.2.1.1.val-i.1.val+
      (e (Fintype.card β:ℝ) (4-i.1.val) i.2.2.1.val-(4-i.1.val:ℕ)) := by
  rcases i with ⟨p,i⟩
  rw [compressed_johnson_same]
  simp only [ite_true,mul_one]

lemma compressed_distinct_tags (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (i j : SplitLabels α β)
    (htag : splitTag α β i ≠ splitTag α β j) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) i j=0 := by
  rcases i with ⟨p,i⟩
  rcases j with ⟨q,j⟩
  exact compressed_johnson_distinct_tags α β hβ p q i j htag

theorem chain_johnson_distinct (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (z w : Blocks α β) (hne : z ≠ w)
    (t : Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1))
    (u : Fin (blockLength (Fintype.card α) 3 (blockA α β w) (blockB α β w)+1)) :
    matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4)
      (chainEquiv α β hα hβ ⟨z,t⟩) (chainEquiv α β hα hβ ⟨w,u⟩)=0 := by
  apply compressed_distinct_tags
  change blockTag α β z ≠ blockTag α β w
  exact fun h => hne (blockTag_injective α β h)

theorem chain_johnson_diagonal (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (z : Blocks α β)
    (t : Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1)) :
    matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4)
      (chainEquiv α β hα hβ ⟨z,t⟩) (chainEquiv α β hα hβ ⟨z,t⟩)=
      finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α) (blockA α β z) (blockB α β z) t t := by
  rw [compressed_diagonal]
  exact diagonal_from_johnson_eigenvalues (Fintype.card α) (Fintype.card β)
    (blockA α β z) (blockB α β z) (by omega) z.1.2.2 t

end FiniteJohnson.Occupancy
