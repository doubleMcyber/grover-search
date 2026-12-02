import QuantumComputationSpecs.Algorithms.Grover
import Track2Grover.FindAnyLowerBound
import P1Upgrade.FindAnyAllPos

/-!
# P1-04: Exact Asymptotic Infimum `1 / 2 + 1 / π` for ALL Positive Integers `m, k > 0`

Upgrades `Track2Grover.FindAnyLowerBound.exact_infimum` from the `121`-cell dyadic grid
`groverGrid × groverGrid` (`m, k ∈ {2^0, ..., 2^10}`) to **every** positive integer pair
`m, k : ℕ` with `0 < m` and `0 < k`, using the exact same parallel eigenvector-locking circuit
from `Track2Grover.Any.FindAny` (with the grid-membership hypothesis replaced by `1 ≤ m` and
`1 ≤ k` in `P1Upgrade.FindAnyAllPos`).
-/

namespace P1Upgrade.AllPositiveInfimum

open QuantumComputation.Specs Real Operator
open scoped NNRat

/-- For EVERY positive integer pair `(m, k)` (`0 < m`, `0 < k`) and every real `R > 1 / 2 + 1 / π`,
the parallel eigenvector-locking circuit realizes eventual relative cost `R`. -/
theorem arbitrarily_close_all_pos {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {R : ℝ}
    (hR : 1 / 2 + 1 / Real.pi < R) :
    Track2Grover.FindAnyLowerBound.Feasible m k R := by
  refine ⟨fun n ↦ P1Upgrade.FindAnyAllPos.qubits n m k,
    fun n ↦ P1Upgrade.FindAnyAllPos.circuit Grover.Var.res n m k, ?_, ?_⟩
  · intro n hn hkn S hS
    exact P1Upgrade.FindAnyAllPos.correctness_of_pos Grover.Var.res hn hm hk hkn hS
  · apply P1Upgrade.FindAnyAllPos.rel_cost_of_margin_of_pos Grover.Var.res hm hk R
    have h := mul_lt_mul_of_pos_right hR (show 0 < π / 4 by positivity)
    have he : (1 / 2 + 1 / π) * (π / 4) = π / 8 + 1 / 4 := by
      field_simp
      ring
    linarith

/-- For EVERY positive integer pair `(m, k)` (`0 < m`, `0 < k`), the exact greatest lower bound of
all feasible eventual relative costs in the full `OracleDynamicCircuit` model is `1 / 2 + 1 / π`. -/
theorem exact_infimum_all_pos {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    IsGLB {R : ℝ | Track2Grover.FindAnyLowerBound.Feasible m k R} (1 / 2 + 1 / Real.pi) := by
  refine ⟨fun R hR ↦ Track2Grover.FindAnyLowerBound.asymptotic_real hm hk hR, ?_⟩
  intro x hx
  by_contra! h
  obtain ⟨a, ha, hax⟩ := exists_between h
  exact (not_le_of_gt hax) (hx (arbitrarily_close_all_pos hm hk ha))

#print axioms arbitrarily_close_all_pos
#print axioms exact_infimum_all_pos

end P1Upgrade.AllPositiveInfimum
