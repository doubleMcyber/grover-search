import ChainEntries

/-! The adjacent entries within each complete primitive chain. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks

theorem chain_johnson_upper (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (z : Blocks α β)
    (t : ℕ) (ht : t < blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)) :
    matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4)
      (chainEquiv α β hα hβ ⟨z,⟨t,by omega⟩⟩)
      (chainEquiv α β hα hβ ⟨z,⟨t+1,by omega⟩⟩)=
      finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α) (blockA α β z) (blockB α β z)
        ⟨t,by omega⟩ ⟨t+1,by omega⟩ := by
  classical
  let a := blockA α β z
  let b := blockB α β z
  have ha : 2*a ≤ Fintype.card α := z.1.2.1
  have hab : a+b ≤ 4 := z.1.2.2
  have ht' : t < min (Fintype.card α-2*a) (4-(a+b)) := ht
  have hp4 : a+t < 4 := by omega
  have hps : a+t+1 ≤ Fintype.card α := by omega
  let p : Fin 4 := ⟨a+t,hp4⟩
  let lo := chainEquiv α β hα hβ ⟨z,⟨t,by omega⟩⟩
  let hi := chainEquiv α β hα hβ ⟨z,⟨t+1,by omega⟩⟩
  have hraw := compressed_johnson_adjacent α β (by omega) p hps hi.2.1 hi.2.2 lo.2.1 lo.2.2
  have hs : matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4) hi lo=
      (upEdge (Fintype.card α) (a+t) a*
        (if (⟨a,z.2.1⟩ : PrimitiveTag α)=⟨a,z.2.1⟩ then 1 else 0))*
      (upEdge (Fintype.card β) (3-(a+t)) b*
        (if (⟨b,z.2.2⟩ : PrimitiveTag β)=⟨b,z.2.2⟩ then 1 else 0)) := hraw
  simp only [ite_true,mul_one] at hs
  have hsym : (matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4))ᵀ=
      matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4) :=
    matrixInSplitBasis_symmetric α β (by omega) _ (johnson_matrix_symmetric (α ⊕ β) 4)
  calc
    _ = matrixInSplitBasis α β (by omega) (johnson (α ⊕ β) 4) hi lo :=
      congrArg (fun M => M hi lo) hsym
    _ = upEdge (Fintype.card α) (a+t) a*upEdge (Fintype.card β) (3-(a+t)) b := hs
    _ = _ := upper_from_incidence_edges (Fintype.card α) (Fintype.card β) a b t (by omega) ha hab ht

end FiniteJohnson.Occupancy
