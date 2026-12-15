import JohnsonSupremum

/-!
Deliberately wrong controls. Every declaration in this file must be rejected.

* `control_floor_plus_one`: the proof of `relCost_floor_johnson_sup` reused for a goal that is
  one larger. Rejection shows only that the supplied proof does not prove the altered goal.
* `control_PJ_nonpos`: the false statement `PJ m k ≤ 0` with a plausible proof attempt.
  `JohnsonSupremum.not_PJ_nonpos` proves its negation, so this statement is false.
-/

noncomputable section

namespace JohnsonSupremumControls

open JohnsonSupremum

theorem control_floor_plus_one (F : GroverParallel.FindAllFiller)
    (hF : GroverParallel.SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true) :
    PJ m k / norml m k + 1 ≤ (F.relCost m k : ℝ) :=
  (div_le_div_of_nonneg_right (PJ_le_PJdom hm) (norml_pos hm hk).le).trans
    (relCost_floor_johnson_sup_dom F hF m k hm hk hcell)

theorem control_PJ_nonpos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : PJ m k ≤ 0 := by
  unfold PJ
  refine csSup_le (valAll_nonempty m k) ?_
  rintro v ⟨c, hc, rfl⟩
  exact (obj_le_obj_abs k c).trans (le_of_eq (obj_zero k))

end JohnsonSupremumControls

end
