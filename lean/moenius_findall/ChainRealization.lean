import ChainCoordinates
import AddressTransport

/-! Transfer on the actual complete split subset space. -/

open scoped Matrix Polynomial
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks Polynomial

/-- The only operator action still required after constructing the complete coordinates. -/
def GroupedJohnsonAction44 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β)
    (x : lev (α ⊕ β) 4 → ℝ) (z : Blocks α β),
      chainCoordinates α β hα hβ (johnson (α ⊕ β) 4*ᵥx) z=
        finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α)
          (blockA α β z) (blockB α β z)*ᵥchainCoordinates α β hα hβ x z

theorem chain_gap_parity_of_johnson_action (α β : Type) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β)
    (hJ : ∀ (x : lev (α ⊕ β) 4 → ℝ) (z : Blocks α β),
      chainCoordinates α β hα hβ (johnson (α ⊕ β) 4*ᵥx) z=
        finiteJacobi (Fintype.card α+Fintype.card β) (Fintype.card α)
          (blockA α β z) (blockB α β z)*ᵥchainCoordinates α β hα hβ x z)
    (c : ℕ → ℝ) (x : lev (α ⊕ β) 4 → ℝ) :
    qform (fun S T => gapPotential (α ⊕ β) 3 c S T-
      leftParity S*gapPotential (α ⊕ β) 3 c S T*leftParity T) x=
      ∑ z, qform (parityBlock (Fintype.card α) (blockA α β z) (blockB α β z) c
        (1/((Fintype.card α+Fintype.card β:ℕ):ℝ))) (chainCoordinates α β hα hβ x z) := by
  have hpoly : (fun S T => gapPotential (α ⊕ β) 3 c S T-
      leftParity S*gapPotential (α ⊕ β) 3 c S T*leftParity T)=
    (fun S T => aeval (johnson (α ⊕ β) 4) (gapPoly (Fintype.card α+Fintype.card β) 3 c) S T-
      leftParity S*aeval (johnson (α ⊕ β) 4) (gapPoly (Fintype.card α+Fintype.card β) 3 c) S T*leftParity T) := by
    funext S T
    simpa only [Fintype.card_sum,leftParity] using
      gap_parity_eq_polynomial 3 c (fun S => S.1.toLeft.card) S T
  rw [hpoly]
  exact parity_form_of_actions (Fintype.card α+Fintype.card β) (Fintype.card α)
    (blockA α β) (blockB α β) c (by omega) (chainCoordinates α β hα hβ)
    (chainCoordinates_energy α β hα hβ) (johnson (α ⊕ β) 4) leftParity hJ
    (chainCoordinates_parity α β hα hβ) x

end FiniteJohnson.Occupancy
