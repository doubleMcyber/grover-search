import QC22Asymptotic
import ConditionalFour
import PathIdentification
import LadderBasis
import TensorCoordinates
import FiniteJacobi
import OrthogonalTransfer
import SectorAction
import CompressedJohnson
import ChainCoordinates
import AddressTransport
import UpGram
import AdjacentGram
import JacobiCoefficients
import ChainRealization
import CompleteJohnson
import OffBlock
import ChainEntries
import ChainAdjacent
import ChainMatrix
import CanonicalAssembly
import UnconditionalFour

/-! All delivered four-target modules. -/

namespace FiniteJohnson.AsymptoticFour

theorem solvesFindAll_four_four_of_canonical
    (h : FourBlocks.CanonicalRepresentation44)
    (F : GroverParallel.FindAllFiller) (hF : GroverParallel.SolvesFindAll F)
    (hcell : F.cells 4 4=true) : johnson44 ≤ (F.relCost 4 4:ℝ) :=
  solvesFindAll_four_four_of_representation (FourBlocks.canonical_representation_implies_remaining h) F hF hcell

end FiniteJohnson.AsymptoticFour
