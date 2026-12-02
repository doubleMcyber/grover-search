import CanonicalAssembly
import ChainMatrix

/-! Unconditional four-target Find-All lower bound against the original specification. -/

namespace FiniteJohnson.AsymptoticFour
open GroverParallel GeneralRepresentation FourBlocks Occupancy

theorem remainingTask44 : RemainingTask44 :=
  remaining_of_grouped_johnson grouped_johnson_action44

theorem canonicalRepresentation44 : CanonicalRepresentation44 :=
  canonical_of_grouped_johnson grouped_johnson_action44

theorem solvesFindAll_four_four (F : FindAllFiller) (hF : SolvesFindAll F)
    (hcell : F.cells 4 4=true) : johnson44 ≤ (F.relCost 4 4:ℝ) :=
  solvesFindAll_four_four_of_representation remainingTask44 F hF hcell

end FiniteJohnson.AsymptoticFour
