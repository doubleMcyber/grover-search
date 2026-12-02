import FindAllParity
import LowerBounds.Grover.FindAllFloorCoreSlots
import Mathlib

/-!
# The unscaled synchronous find-all floor

The finite-size parity block estimates enter only through `hY`. This theorem
connects those estimates to the existing specification and average-cost proof.
-/

open QuantumComputation.Specs Operator ResourceCounting GroverLowerBound
open QuantumComputation.Specs.Grover (Var)
open scoped Matrix

namespace GroverParallel

/-- The existing floor argument accepts the parity-certified potential without
dividing it by the number of slots. -/
theorem fa_floor_core_parity {n m k Q : ℕ} (hk : 1 ≤ k) (hkN : k ≤ 2 ^ n)
    (c : OracleDynamicCircuit (Unitary (2 ^ Q)) Var Q ((n + 1) * m))
    (hmeets : MeetsFindAllSpec k c) (Y : KSet n k → KSet n k → ℝ)
    (hY : ∀ B : Finset (Fin (2 ^ n)), B.card ≤ m →
      HY (d := 2 ^ Q) Y (ParitySlots.sigma B))
    (hdiag : ∀ S, Y S S ≤ 0) (bound : ℝ)
    (hbound : AvgOracleCostBound k
      (fun S => CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
      (fun S => programOf c S) bound) :
    ∑ S, ∑ S', Y S S' ≤ ((2 ^ n).choose k : ℝ) * bound :=
  fa_floor_core_m hk hkN c hmeets Y
    (fun i r v => ParitySlots.hH_parallel_parity Y hY i r v) hdiag bound hbound

end GroverParallel

#print axioms GroverParallel.fa_floor_core_parity
