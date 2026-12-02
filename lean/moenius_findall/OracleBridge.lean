import GeneralizedPotential

/-! Tensoring a real quadratic-form certificate with arbitrary complex workspace.
This module uses the existing `HY` definition without changing its bound. -/
namespace FiniteJohnson
open GroverParallel GroverLowerBound

/-- A real quadratic-form bound gives the original complex-valued `HY`. -/
theorem HY_of_real_quadratic {ι : Type} [Fintype ι] {d : ℕ}
    (Y : ι → ι → ℝ) (D : ι → ℝ)
    (h : ∀ x : ι → ℝ,
      ∑ S, ∑ T, (Y S T-D S*Y S T*D T)*x S*x T ≤ ∑ S, (x S)^2) :
    HY (d := d) Y D := by
  intro u
  have hcoord : ∀ j : Fin d,
      ∑ S, ∑ T, (Y S T-D S*Y S T*D T)*
        ((u S j).re*(u T j).re+(u S j).im*(u T j).im) ≤
      ∑ S, ((u S j).re^2+(u S j).im^2) := by
    intro j
    have hr := h (fun S => (u S j).re)
    have hi := h (fun S => (u S j).im)
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
    exact add_le_add hr hi
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hcoord j)
  have heq : ∀ S T,
      (∑ j, star (u S j)*u T j).re =
      ∑ j, ((u S j).re*(u T j).re+(u S j).im*(u T j).im) := by
    intro S T
    simp [Complex.re_sum, Complex.mul_re]
  simp only [heq, Finset.mul_sum]
  simp only [nsq, Complex.normSq_apply, pow_two] at hs ⊢
  calc
    _ = ∑ j, ∑ S, ∑ T, (Y S T-D S*Y S T*D T)*
        ((u S j).re*(u T j).re+(u S j).im*(u T j).im) := by
      calc
        _ = ∑ S, ∑ j, ∑ T, (Y S T-D S*Y S T*D T)*
            ((u S j).re*(u T j).re+(u S j).im*(u T j).im) :=
          Finset.sum_congr rfl (fun S _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ ≤ ∑ j, ∑ S, ((u S j).re*(u S j).re+(u S j).im*(u S j).im) := hs
    _ = _ := by rw [Finset.sum_comm]

#print axioms HY_of_real_quadratic
end FiniteJohnson
