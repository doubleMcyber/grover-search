import GeneralizedValue
import JointFindAllCore
import LowerBounds.Grover.FindAllSlotsStatement
import LowerBounds.Grover.FindAllFloorCoreSlots
import LowerBounds.Grover.FindAllOneSlotBound

/-!
Conditional bridges to the unchanged circuit specification. The synchronous
oracle-drop premise is explicit. It is not supplied by the block-model lemmas.
-/

open QuantumComputation.Specs Operator ResourceCounting Filter Real
open scoped Matrix QHLExpectation ComplexOrder MatrixOrder ENNReal NNReal NNRat
open QuantumComputation.Specs.Grover (Var)
namespace FiniteJohnson
open GroverParallel GroverLowerBound

/-- The generalized potential's value is a finite circuit lower bound once
its actual synchronous oracle-drop hypothesis has been proved. -/
theorem generalized_finite_floor {n m k Q : ℕ} (hN : 2*(k+1) ≤ 2^n)
    (weights : ℕ → ℝ)
    (c : OracleDynamicCircuit (Unitary (2^Q)) Var Q ((n+1)*m))
    (hmeets : MeetsFindAllSpec (k+1) c)
    (hH : ∀ (i : ℕ) (r : QRegister ((n+1)*m) Q) (v : KSet n (k+1) → Fin (2^Q) → ℂ),
      let Y := fun S T => gapPotential (Fin (2^n)) k weights
        (kEquiv n (k+1) S) (kEquiv n (k+1) T)
      gramY Y v - gramY Y (fun S => GK n m (k+1) Q S i r *ᵥ v S) ≤ ∑ S, nsq (v S))
    (bound : ℝ)
    (hbound : AvgOracleCostBound (k+1)
      (fun S => CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
      (fun S => programOf c S) bound) :
    gapValue (2^n) k weights ≤ bound := by
  have hN' : 2*(k+1) ≤ Fintype.card (Fin (2^n)) := by simpa using hN
  have hkN : k+1 ≤ 2^n := by omega
  have hcore := fa_floor_core_m (by omega : 1 ≤ k+1) hkN c hmeets
    (fun S T => gapPotential (Fin (2^n)) k weights
      (kEquiv n (k+1) S) (kEquiv n (k+1) T)) hH
    (fun S => le_of_eq (gapPotential_diag _ _ _ _)) bound hbound
  have key : ∀ G : lev (Fin (2^n)) (k+1) → lev (Fin (2^n)) (k+1) → ℝ,
      ∑ S, ∑ T, G (kEquiv n (k+1) S) (kEquiv n (k+1) T) = ∑ S, ∑ T, G S T :=
    fun G =>
      (Finset.sum_congr rfl fun S _ => Equiv.sum_comp (kEquiv n (k+1)) (fun T => G _ T)).trans
        (Equiv.sum_comp (kEquiv n (k+1)) (fun S => ∑ T, G S T))
  rw [key (gapPotential (Fin (2^n)) k weights), gapPotential_sum _ _ _ hN', Fintype.card_fin] at hcore
  have hpos : (0 : ℝ) < ((2^n).choose (k+1) : ℕ) := by
    exact_mod_cast Nat.choose_pos hkN
  exact le_of_mul_le_mul_left hcore hpos

/-- An epsilon bridge stated directly against the existing filler predicate.
The finite-certificate premise is intentionally visible. -/
theorem relCost_floor_of_eps (m k : ℕ) (L : ℝ)
    (hfinite : ∀ ε > 0, ∀ F : FindAllFiller, SolvesFindAll F → F.cells m k = true →
      L-ε ≤ (F.relCost m k : ℝ)) :
    ∀ F : FindAllFiller, SolvesFindAll F → F.cells m k = true →
      L ≤ (F.relCost m k : ℝ) := by
  intro F hF hcell
  exact JointFindAllCore.asymptotic_relCost_le_of_eps L _
    (fun ε hε => hfinite ε hε F hF hcell)

#print axioms generalized_finite_floor
#print axioms relCost_floor_of_eps
end FiniteJohnson
