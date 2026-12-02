import FindAllParity
import JointFindAllCore

/-!
# From real quadratic block certificates to `HY`

This is a reusable interface for the finite-size parity block task. It does not
assert any unproved identification of a Johnson block with a tridiagonal matrix.
-/

open QuantumComputation.Specs Operator GroverLowerBound
open scoped Matrix

namespace GroverParallel.ParitySlots

/-- A real quadratic certificate suffices for the complex, vector-valued `HY`. -/
theorem HY_of_real_quadratic {ι : Type} [Fintype ι] {d : ℕ}
    (Y : ι → ι → ℝ) (D : ι → ℝ)
    (h : ∀ x : ι → ℝ,
      ∑ S, ∑ T, (Y S T - D S * Y S T * D T) * x S * x T ≤ ∑ S, (x S) ^ 2) :
    HY (d := d) Y D := by
  intro u
  let A := fun S T => Y S T - D S * Y S T * D T
  have hj : ∀ j : Fin d,
      (∑ S, ∑ T, A S T * (u S j).re * (u T j).re) +
        (∑ S, ∑ T, A S T * (u S j).im * (u T j).im) ≤
      (∑ S, (u S j).re ^ 2) + ∑ S, (u S j).im ^ 2 :=
    fun j => add_le_add (h (fun S => (u S j).re)) (h (fun S => (u S j).im))
  have htotal := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hj j)
  have swap3 (f : ι → ι → Fin d → ℝ) :
      (∑ S, ∑ T, ∑ j, f S T j) = ∑ j, ∑ S, ∑ T, f S T j := by
    calc (∑ S, ∑ T, ∑ j, f S T j) = ∑ S, ∑ j, ∑ T, f S T j :=
          Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hleft :
      ∑ S, ∑ T, A S T * (∑ j, star (u S j) * u T j).re =
      ∑ j, ((∑ S, ∑ T, A S T * (u S j).re * (u T j).re) +
        ∑ S, ∑ T, A S T * (u S j).im * (u T j).im) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.mul_sum, mul_add]
    simp_rw [Finset.sum_add_distrib, ← mul_assoc]
    exact congrArg₂ (· + ·) (swap3 _) (swap3 _)
  have hright :
      ∑ S, nsq (u S) = ∑ j, ((∑ S, (u S j).re ^ 2) + ∑ S, (u S j).im ^ 2) := by
    simp only [nsq, Complex.normSq_apply, ← sq, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  change (∑ S, ∑ T, A S T * (∑ j, star (u S j) * u T j).re) ≤ ∑ S, nsq (u S)
  rw [hleft, hright]
  exact htotal

/-- Kadlec's weighted Schur certificate supplies `HY` after an exact real
quadratic identification. The identification is an explicit hypothesis. -/
theorem HY_of_tridiag_schur {L d : ℕ}
    (Y : Fin (L + 1) → Fin (L + 1) → ℝ) (D : Fin (L + 1) → ℝ)
    (y : ℕ → ℝ) (w : Fin (L + 1) → ℝ) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, JointFindAllCore.tridiagApply L (fun t => |y t|) w i ≤ w i)
    (hblock : ∀ x : Fin (L + 1) → ℝ,
      ∑ S, ∑ T, (Y S T - D S * Y S T * D T) * x S * x T =
        JointFindAllCore.tridiagQuad L y x) :
    HY (d := d) Y D := by
  apply HY_of_real_quadratic Y D
  intro x
  rw [hblock x]
  have h := JointFindAllCore.schur_test_tridiag_quad L y w 1 hw
    (fun i => by simpa using hrow i) x
  exact (le_abs_self _).trans (by simpa [JointFindAllCore.sqNorm] using h)

end GroverParallel.ParitySlots

#print axioms GroverParallel.ParitySlots.HY_of_real_quadratic
#print axioms GroverParallel.ParitySlots.HY_of_tridiag_schur
