import QuantumComputationSpecs.Algorithms.Grover
import Track2Grover.FindAnyLowerBound
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# P1-01: Machine-Checked Bridge from Upstream `Grover.lean` Submissions to `FindAnyLowerBound.Feasible`

Formalizes the exact 8-declaration submission interface of
`QuantumComputationSpecs/ChallengeJsons/Algorithms/GroverFindAnyRelCost.json` directly over
`QuantumComputation.Specs` (without invoking any `sorryAx` challenge hole) and proves:

1. `submission_feasible`: every valid upstream `GroverFindAnySubmission` claiming cell `(m, k)`
   satisfies `Track2Grover.FindAnyLowerBound.Feasible m k (sub.relCost m k : ℝ)` by definitional
   equality (`rfl`) of the compiled program, correctness specification, and average cost predicate.
2. `submission_relCost_ge`: every claimed cell of any valid submission satisfies
   `(1 / 2 + 1 / Real.pi : ℝ) ≤ (sub.relCost m k : ℝ)`.
3. `submission_relCost_gt`: strict inequality `(1 / 2 + 1 / Real.pi : ℝ) < (sub.relCost m k : ℝ)`
   via Mathlib's `irrational_pi` (since `sub.relCost m k : ℚ≥0` is rational while `1 / 2 + 1 / π`
   is irrational).
4. `tighterFindAnySubmission`: a zero-`sorry` witness instantiating `GroverFindAnySubmission`
   from `QuantumComputation.Specs.GroverSolution.FindAny` (the exact implementation wrapped by
   `Track2Grover.TighterFindAny`, which cannot be imported simultaneously with
   `QuantumComputationSpecs.Algorithms.Grover` because both declare the same top-level names in
   `QuantumComputation.Specs`).
-/

namespace P1Upgrade.SubmissionBridge

open Real Operator ResourceCounting QuantumComputation.Specs
open QProg.Notation
open scoped NNReal NNRat

/-- Exact 8-declaration interface of `GroverFindAnyRelCost.json` over the frozen definitions of
`QuantumComputationSpecs.Algorithms.Grover` (`cells`, `cells_nonempty`, `cells_mem_grid`,
`qubits`, `circuit`, `correctness`, `relCost`, `rel_cost`). -/
structure GroverFindAnySubmission where
  /-- Selects which cells `(m, k)` of `groverGrid` the submission claims (`groverFindAnyCells`). -/
  cells : ℕ → ℕ → Bool
  /-- At least one cell is claimed (`groverFindAnyCells_nonempty`). -/
  cells_nonempty : ∃ m k, cells m k = true
  /-- Every claimed cell lies on `groverGrid` (`groverFindAnyCells_mem_grid`). -/
  cells_mem_grid : ∀ {m k : ℕ}, cells m k = true → m ∈ groverGrid ∧ k ∈ groverGrid
  /-- Total number of qubits used (`groverFindAnyQubits`). -/
  qubits : ℕ → ℕ → ℕ → ℕ
  /-- Parallel query-model dynamic circuit (`groverFindAnyCircuit`). -/
  circuit : ∀ n m k : ℕ,
    OracleDynamicCircuit (Unitary (2 ^ qubits n m k)) Grover.Var
      (qubits n m k) ((n + 1) * m)
  /-- Probability-one correctness on every claimed cell (`groverFindAny_correctness`). -/
  correctness : ∀ {n m k : ℕ}, 1 ≤ n → cells m k = true → k ≤ 2 ^ n →
    ∀ {S : Finset (Fin (2 ^ n))}, S ∈ groverTargetSets n k →
      ⦃ ⊤ ⦄
      (qset ;; (circuit n m k).compile QProg.qAssign (groverParallelMarkingOracle m S))
      ⦃ fun σ ↦ ⌜∃ x ∈ S, σ Grover.Var.res = x.val⌝ ⦄
  /-- Claimed asymptotic expected parallel-round cost ratio (`groverFindAnyRelCost`). -/
  relCost : ℕ → ℕ → ℚ≥0
  /-- Asymptotic uniform-average expected parallel-round cost bound (`groverFindAny_rel_cost`). -/
  rel_cost : ∀ {m k : ℕ}, cells m k = true →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, k ≤ 2 ^ n →
      AvgOracleCostBound k
        (fun S ↦ CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (fun S ↦ qset ;; (circuit n m k).compile QProg.qAssign (groverParallelMarkingOracle m S))
        (relCost m k * vanillaFindAnyCost n m k)

/-- Compiled program of a submission, matching `groverFindAnyProgram` verbatim. -/
noncomputable abbrev GroverFindAnySubmission.program (sub : GroverFindAnySubmission)
    (n m k : ℕ) (oracle : Unitary (2 ^ ((n + 1) * m))) :
    QProg Grover.Var (2 ^ sub.qubits n m k) :=
  qset ;; (sub.circuit n m k).compile QProg.qAssign oracle

/-- Definitional identity between the upstream submission program and `Track2Grover.Lower.program`. -/
theorem submission_program_eq_lower (sub : GroverFindAnySubmission) (n m k : ℕ)
    (S : Finset (Fin (2 ^ n))) :
    sub.program n m k (groverParallelMarkingOracle m S) =
      Track2Grover.Lower.program (sub.circuit n m k) S :=
  rfl

/-- Definitional identity between upstream submission correctness and `Track2Grover.Lower.Correct`. -/
theorem submission_correct_eq_lower (sub : GroverFindAnySubmission) {n m k : ℕ}
    (hn : 1 ≤ n) (hmk : sub.cells m k = true) (hkN : k ≤ 2 ^ n) :
    Track2Grover.Lower.Correct (sub.circuit n m k) k :=
  fun _ hS ↦ sub.correctness hn hmk hkN hS

/-- Definitional identity between upstream submission average cost and `Track2Grover.Lower.AvgBound`. -/
theorem submission_avgBound_eq_lower (sub : GroverFindAnySubmission) {m k : ℕ}
    (hmk : sub.cells m k = true) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, k ≤ 2 ^ n →
      Track2Grover.Lower.AvgBound (sub.circuit n m k) k
        ((sub.relCost m k : ℝ) * vanillaFindAnyCost n m k) :=
  sub.rel_cost hmk

/-- Every valid upstream `GroverFindAny` submission claiming `(m, k)` witnesses
`Track2Grover.FindAnyLowerBound.Feasible m k (sub.relCost m k : ℝ)`. -/
theorem submission_feasible (sub : GroverFindAnySubmission) {m k : ℕ}
    (hmk : sub.cells m k = true) :
    Track2Grover.FindAnyLowerBound.Feasible m k (sub.relCost m k : ℝ) :=
  ⟨fun n ↦ sub.qubits n m k,
   fun n ↦ sub.circuit n m k,
   fun _ hn hkN ↦ submission_correct_eq_lower sub hn hmk hkN,
   submission_avgBound_eq_lower sub hmk⟩

/-- Every claimed cell `(m, k)` of any valid upstream `GroverFindAny` submission satisfies the
sharp asymptotic lower bound `1 / 2 + 1 / π ≤ relCost m k`. -/
theorem submission_relCost_ge (sub : GroverFindAnySubmission) {m k : ℕ}
    (hmk : sub.cells m k = true) :
    (1 / 2 + 1 / Real.pi : ℝ) ≤ (sub.relCost m k : ℝ) := by
  have hgrid := sub.cells_mem_grid hmk
  have hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (GroverSolution.one_le_of_mem_groverGrid hgrid.1)
  have hk : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (GroverSolution.one_le_of_mem_groverGrid hgrid.2)
  exact Track2Grover.FindAnyLowerBound.asymptotic_real hm hk (submission_feasible sub hmk)

/-- The sharp asymptotic constant `1 / 2 + 1 / π` is irrational (from Mathlib's `irrational_pi`). -/
theorem irrational_half_add_inv_pi : Irrational (1 / 2 + 1 / Real.pi : ℝ) := by
  rintro ⟨q, hq⟩
  apply irrational_pi
  refine ⟨(q - 1 / 2)⁻¹, ?_⟩
  have hq' : (q : ℝ) = 1 / 2 + 1 / Real.pi := hq
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : (q : ℝ) - 1 / 2 ≠ 0 := by
    rw [hq']
    linarith [one_div_pos.mpr hpi]
  push_cast
  rw [hq']
  field_simp
  ring

/-- Because `sub.relCost m k : ℚ≥0` is rational and `1 / 2 + 1 / π` is irrational, every claimed
cell of any valid upstream `GroverFindAny` submission strictly exceeds `1 / 2 + 1 / π`. -/
theorem submission_relCost_gt (sub : GroverFindAnySubmission) {m k : ℕ}
    (hmk : sub.cells m k = true) :
    (1 / 2 + 1 / Real.pi : ℝ) < (sub.relCost m k : ℝ) := by
  refine lt_of_le_of_ne (submission_relCost_ge sub hmk) ?_
  intro heq
  exact irrational_half_add_inv_pi ⟨(sub.relCost m k : ℚ), by simpa using heq.symm⟩

/-- Concrete zero-`sorry` witness instantiating `GroverFindAnySubmission` from
`QuantumComputation.Specs.GroverSolution.FindAny` (the exact underlying implementation exported
by `Track2Grover.TighterFindAny`). -/
noncomputable def tighterFindAnySubmission : GroverFindAnySubmission where
  cells := GroverSolution.FindAny.cells
  cells_nonempty := GroverSolution.FindAny.cells_nonempty
  cells_mem_grid := GroverSolution.FindAny.cells_mem_grid
  qubits := GroverSolution.FindAny.qubits
  circuit := fun n m k ↦ GroverSolution.FindAny.circuit Grover.Var.res n m k
  correctness := @fun _ _ _ hn hmk hkN _ hS ↦
    GroverSolution.FindAny.correctness Grover.Var.res hn hmk hkN hS
  relCost := GroverSolution.FindAny.relCost
  rel_cost := fun hmk ↦ GroverSolution.FindAny.rel_cost Grover.Var.res hmk

theorem tighterFindAnySubmission_relCost_eq (m k : ℕ) :
    tighterFindAnySubmission.relCost m k =
      257079632679489661923 / 314159265358979323846 :=
  rfl

theorem tighterFindAnySubmission_relCost_gt {m k : ℕ}
    (hmk : tighterFindAnySubmission.cells m k = true) :
    (1 / 2 + 1 / Real.pi : ℝ) < (tighterFindAnySubmission.relCost m k : ℝ) :=
  submission_relCost_gt tighterFindAnySubmission hmk

#print axioms submission_program_eq_lower
#print axioms submission_correct_eq_lower
#print axioms submission_avgBound_eq_lower
#print axioms submission_feasible
#print axioms submission_relCost_ge
#print axioms irrational_half_add_inv_pi
#print axioms submission_relCost_gt
#print axioms tighterFindAnySubmission
#print axioms tighterFindAnySubmission_relCost_eq
#print axioms tighterFindAnySubmission_relCost_gt

end P1Upgrade.SubmissionBridge
