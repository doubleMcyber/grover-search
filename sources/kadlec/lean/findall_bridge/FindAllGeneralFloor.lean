/-
Copyright 2026 Robert Kadlec

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FindAllGeneralHY
import JointFindAllCore
import LowerBounds.Grover.FindAllOracleSlots
import LowerBounds.Grover.FindAllFloorCoreSlots
import LowerBounds.Grover.FindAllOneSlotBound
import LowerBounds.Grover.FindAllSlotsStatement
import LowerBounds.Grover.ParallelOracle
import Mathlib

/-!
# Unconditional End-to-End Non-Decomposed `m`-Slot Find-All Floor Against Google's `SolvesFindAll`

Completes BOTH halves of the general `(m, k)` Find-All bridge unconditionally against Google's
`SolvesFindAll` specification (`QuantumComputation.Specs`):

1. `hH_multi_nondecomp`: exact `m`-slot oracle drop bound `gramY Y v - gramY Y (GK S v) ≤ ∑ S, nsq (v S)`
   from `∀ B, B.card ≤ m → HY Y (fun S => (-1)^|S ∩ B|)` (no `1 / m` telescoping loss!), proved
   by decomposing each single-slot marking oracle on `Fin (2 ^ (n + 1))`, embedding via `QRegister.embedMatrix`,
   and multiplying the pairwise-commuting slot projector resolutions across disjoint wires.
2. `relCost_floor_general_johnson`: **master unconditional theorem for ALL `m ≥ 1, k ≥ 1`**:
   every nonnegative weight sequence `c : ℕ → ℝ` whose limiting tridiagonal blocks `b < k` have
   quadratic-form norm `≤ 1` yields the unconditional asymptotic `relCost` floor
     `(∑ r < k, c r / (2 √(k - r))) / ((π / 4) * groverHarmonicSqrtSum k / √m) ≤ (F.relCost m k : ℝ)`
   for every filler `F` satisfying `SolvesFindAll F`.
3. Concrete unconditional corollaries against `SolvesFindAll`:
   - `relCost_floor_rational_schur`: generic zero-sqrt rational Schur instantiation for any `(m, k)`.
   - `relCost_floor_4_4_unconditional`: unconditional `(11454 / 10000) * (1 / π) ≤ F.relCost 4 4`.
   - `relCost_floor_dimer_unconditional`: unconditional dimerization floor for ALL `2 * k ≤ m`
     (covers all 45 open `2 ≤ k ≤ m / 2` cells, including `+33.43%` at `(128, 64)` and `(1024, 512)`).
-/

open QuantumComputation.Specs Operator ResourceCounting Filter Real
open scoped Matrix QHLExpectation ComplexOrder MatrixOrder ENNReal NNReal NNRat
open QuantumComputation.Specs.Grover (Var)
open QuantumComputation.Specs.Grover.Var (res)

namespace GroverParallel

open GroverLowerBound

/-! ### 1. Non-decomposed `m`-slot oracle drop bound (`hH_multi_nondecomp`) -/

private abbrev mkTabG {n : ℕ} (S : Finset (Fin (2 ^ n))) : Fin (2 ^ n) → Fin (2 ^ 1) :=
  fun x => if x ∈ S then (1 : Fin (2 ^ 1)) else 0

private lemma fin_two_doubleG : ∀ c : Fin (2 ^ 1), c + c = 0 := by decide

private lemma tab_involG {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ 1)) (l : Fin (2 ^ (n + 1))) :
    tableAddPerm f (tableAddPerm f l) = l := by
  apply (splitBasisEquiv n 1).injective
  rw [GroverLowerBound.split_tableAddPerm, GroverLowerBound.split_tableAddPerm]
  refine Prod.ext rfl ?_
  dsimp only
  rw [add_assoc, fin_two_doubleG, add_zero]

private lemma tab_inv_eqG {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ 1)) :
    (tableAddPerm f)⁻¹ = tableAddPerm f :=
  Equiv.ext fun l => Equiv.Perm.inv_eq_iff_eq.mpr (tab_involG f l).symm

private lemma setMarking_saG {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    ((groverSetMarkingOracle S).1).conjTranspose = (groverSetMarkingOracle S).1 := by
  show (((tableAddPerm (mkTabG S))⁻¹).permMatrix ℂ)ᴴ = ((tableAddPerm (mkTabG S))⁻¹).permMatrix ℂ
  rw [Matrix.conjTranspose_permMatrix, inv_inv, tab_inv_eqG]

private lemma laddr_cflipG {n : ℕ} (y : Fin (2 ^ (n + 1))) : laddr (cflip n y) = laddr y := by
  have hm : tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n y) = y :=
    Equiv.apply_symm_apply _ _
  have h := laddr_tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n y)
  rw [hm] at h
  exact h.symm

private lemma localOracle_apply {n : ℕ} (S : Finset (Fin (2 ^ n)))
    (w : Fin (2 ^ (n + 1)) → ℂ) (l : Fin (2 ^ (n + 1))) :
    ((groverSetMarkingOracle S).1 *ᵥ w) l =
      if laddr l ∈ S then w (cflip n l) else w l := by
  show (((tableAddPerm (mkTabG S))⁻¹).permMatrix ℂ *ᵥ w) l = _
  rw [Matrix.permMatrix_mulVec]
  by_cases h : laddr l ∈ S
  · simp only [h, ↓reduceIte]
    have hf : mkTabG S (laddr l) = 1 := by simp [mkTabG, h]
    have hinv : (tableAddPerm (mkTabG S))⁻¹ l = cflip n l := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      have hm : tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n l) = l :=
        Equiv.apply_symm_apply _ _
      have key : tableAddPerm (mkTabG S) (cflip n l) =
          tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n l) := by
        apply (splitBasisEquiv n 1).injective
        rw [split_tableAddPerm, split_tableAddPerm]
        have h1 : mkTabG S (splitBasisEquiv n 1 (cflip n l)).1 = 1 := by
          change mkTabG S (laddr (cflip n l)) = 1
          rw [laddr_cflipG]; exact hf
        exact congrArg (fun y => ((splitBasisEquiv n 1 (cflip n l)).1,
          (splitBasisEquiv n 1 (cflip n l)).2 + y)) h1
      exact (key.trans hm).symm
    change w ((tableAddPerm (mkTabG S))⁻¹ l) = w (cflip n l)
    rw [hinv]
  · simp only [h, ↓reduceIte]
    have hf : mkTabG S (laddr l) = 0 := by simp [mkTabG, h]
    have hinv : (tableAddPerm (mkTabG S))⁻¹ l = l := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (tableAddPerm_eq_self _ l hf).symm
    change w ((tableAddPerm (mkTabG S))⁻¹ l) = w l
    rw [hinv]

/-- Single-slot address projector on `Fin (2 ^ (n + 1))`. -/
private noncomputable def localE (n : ℕ) (x : Fin (2 ^ n)) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.diagonal fun l => if laddr l = x then (1 : ℂ) else 0

/-- Single-slot all-addresses flip unitary on `Fin (2 ^ (n + 1))`. -/
private noncomputable def localF (n : ℕ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  (groverSetMarkingOracle (Finset.univ : Finset (Fin (2 ^ n)))).1

/-- Single-slot resolution of the identity indexed by `Option (Fin (2 ^ n))`. -/
private noncomputable def localP (n : ℕ) (o : Option (Fin (2 ^ n))) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Option.elim o (1 - ∑ x, reflProj (localE n) (localF n) x) (fun x => reflProj (localE n) (localF n) x)

/-- Single-slot eigenvalue sign for `o : Option (Fin (2 ^ n))` and target set `S`. -/
private def localSign {n : ℕ} (o : Option (Fin (2 ^ n))) (S : Finset (Fin (2 ^ n))) : ℝ :=
  Option.elim o 1 (fun x => if x ∈ S then -1 else 1)

private lemma matrix_ext_mulVecG {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ w, M *ᵥ w = N *ᵥ w) : M = N := by
  ext l j
  have h1 := congrFun (h (Pi.single j 1)) l
  simpa [Matrix.mulVec_single_one] using h1

private lemma localE_sa (n : ℕ) (x : Fin (2 ^ n)) : (localE n x)ᴴ = localE n x := by
  unfold localE
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext l
  by_cases h : laddr l = x <;> simp [h]

private lemma localE_id (n : ℕ) (x : Fin (2 ^ n)) : localE n x * localE n x = localE n x := by
  unfold localE
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext l
  split_ifs <;> simp

private lemma localE_orth (n : ℕ) (x y : Fin (2 ^ n)) (hxy : x ≠ y) :
    localE n x * localE n y = 0 := by
  unfold localE
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1; funext l
  by_cases h : laddr l = x
  · simp [h, hxy]
  · simp [h]

private lemma localF_sa (n : ℕ) : (localF n)ᴴ = localF n := setMarking_saG _

private lemma localF_inv (n : ℕ) : localF n * localF n = 1 := by
  have h : (localF n)ᴴ * localF n = 1 :=
    Unitary.star_mul_self_of_mem (groverSetMarkingOracle (Finset.univ : Finset (Fin (2 ^ n)))).2
  rw [localF_sa] at h
  exact h

private lemma localF_comm (n : ℕ) (x : Fin (2 ^ n)) :
    localF n * localE n x = localE n x * localF n := by
  apply matrix_ext_mulVecG
  intro w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext l
  have hF : ∀ u l', (localF n *ᵥ u) l' = u (cflip n l') := fun u l' => by
    unfold localF; rw [localOracle_apply]; simp
  have hE : ∀ u l', (localE n x *ᵥ u) l' = if laddr l' = x then u l' else 0 := fun u l' => by
    unfold localE; rw [Matrix.mulVec_diagonal]; split_ifs <;> simp
  simp only [hF, hE, laddr_cflipG]

private lemma localRefl_sa (n : ℕ) (x : Fin (2 ^ n)) :
    (reflProj (localE n) (localF n) x)ᴴ = reflProj (localE n) (localF n) x := by
  unfold reflProj
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    localE_sa, localF_sa, localF_comm, hhalf]

private lemma localRefl_id (n : ℕ) (x : Fin (2 ^ n)) :
    reflProj (localE n) (localF n) x * reflProj (localE n) (localF n) x =
      reflProj (localE n) (localF n) x := by
  have e1 : localE n x * localF n * localE n x = localE n x * localF n := by
    rw [mul_assoc, localF_comm, ← mul_assoc, localE_id]
  have e2 : localE n x * localF n * (localE n x * localF n) = localE n x := by
    rw [← mul_assoc, e1, mul_assoc, localF_inv, mul_one]
  have e3 : localE n x * (localE n x * localF n) = localE n x * localF n := by
    rw [← mul_assoc, localE_id]
  have hsq : (localE n x - localE n x * localF n) * (localE n x - localE n x * localF n) =
      (localE n x - localE n x * localF n) + (localE n x - localE n x * localF n) := by
    simp only [mul_sub, sub_mul, localE_id, e1, e2, e3]; abel
  unfold reflProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← two_smul ℂ, smul_smul]
  congr 1; norm_num

private lemma localRefl_orth (n : ℕ) (x y : Fin (2 ^ n)) (hxy : x ≠ y) :
    reflProj (localE n) (localF n) x * reflProj (localE n) (localF n) y = 0 := by
  have e : localE n x * localF n * localE n y = localE n x * localE n y * localF n := by
    rw [mul_assoc, localF_comm, ← mul_assoc]
  have e' : localE n x * localF n * (localE n y * localF n) = localE n x * localE n y := by
    rw [← mul_assoc, e, mul_assoc, localF_inv, mul_one]
  have e'' : localE n x * (localE n y * localF n) = localE n x * localE n y * localF n :=
    (mul_assoc _ _ _).symm
  have h0 : (localE n x - localE n x * localF n) * (localE n y - localE n y * localF n) = 0 := by
    simp only [mul_sub, sub_mul, e, e', e'', localE_orth n x y hxy, zero_mul, sub_self]
  unfold reflProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h0, smul_zero]

private lemma localP_props (n : ℕ) :
    (∀ o, (localP n o)ᴴ = localP n o) ∧
    (∀ o, localP n o * localP n o = localP n o) ∧
    (∀ o o', o ≠ o' → localP n o * localP n o' = 0) ∧
    (∑ o : Option (Fin (2 ^ n)), localP n o = 1) := by
  have hsum_l : ∀ x, (∑ y, reflProj (localE n) (localF n) y) * reflProj (localE n) (localF n) x =
      reflProj (localE n) (localF n) x := by
    intro x
    rw [Finset.sum_mul, Finset.sum_eq_single x]
    · exact localRefl_id n x
    · intro y _ hy; exact localRefl_orth n y x hy
    · intro h; exact absurd (Finset.mem_univ x) h
  have hsum_r : ∀ x, reflProj (localE n) (localF n) x * (∑ y, reflProj (localE n) (localF n) y) =
      reflProj (localE n) (localF n) x := by
    intro x
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · exact localRefl_id n x
    · intro y _ hy; exact localRefl_orth n x y (Ne.symm hy)
    · intro h; exact absurd (Finset.mem_univ x) h
  have h0x : ∀ x, (1 - ∑ y, reflProj (localE n) (localF n) y) * reflProj (localE n) (localF n) x = 0 := by
    intro x; rw [sub_mul, one_mul, hsum_l, sub_self]
  have hx0 : ∀ x, reflProj (localE n) (localF n) x * (1 - ∑ y, reflProj (localE n) (localF n) y) = 0 := by
    intro x; rw [mul_sub, mul_one, hsum_r, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | x)
    · simp only [localP, Option.elim_none, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_sum, localRefl_sa]
    · exact localRefl_sa n x
  · rintro (_ | x)
    · simp only [localP, Option.elim_none]
      calc (1 - ∑ y, reflProj (localE n) (localF n) y) * (1 - ∑ y, reflProj (localE n) (localF n) y)
          = (1 - ∑ y, reflProj (localE n) (localF n) y) -
              (1 - ∑ y, reflProj (localE n) (localF n) y) * ∑ y, reflProj (localE n) (localF n) y := by
            rw [mul_sub, mul_one]
        _ = 1 - ∑ y, reflProj (localE n) (localF n) y := by
            rw [Finset.mul_sum, Finset.sum_eq_zero fun y _ => h0x y, sub_zero]
    · exact localRefl_id n x
  · rintro (_ | x) (_ | y) hne
    · exact absurd rfl hne
    · exact h0x y
    · exact hx0 x
    · exact localRefl_orth n x y fun h => hne (congrArg some h)
  · rw [Fintype.sum_option]
    simp only [localP, Option.elim_none, Option.elim_some]
    abel

private lemma localOracle_eq_sum {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    (groverSetMarkingOracle S).1 =
      ∑ o : Option (Fin (2 ^ n)), ((localSign o S : ℝ) : ℂ) • localP n o := by
  apply matrix_ext_mulVecG
  intro w
  funext l
  rw [localOracle_apply, Fintype.sum_option]
  simp only [localSign, localP, Option.elim_none, Option.elim_some, Complex.ofReal_one, one_smul]
  have hrhs :
      ((1 - ∑ x, reflProj (localE n) (localF n) x) +
        ∑ x, (((if x ∈ S then (-1 : ℝ) else 1) : ℝ) : ℂ) • reflProj (localE n) (localF n) x) =
      1 + ∑ x, ((((if x ∈ S then (-1 : ℝ) else 1) : ℝ) : ℂ) - 1) • reflProj (localE n) (localF n) x := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]; abel
  rw [hrhs]
  have hproj : ∀ x, (reflProj (localE n) (localF n) x *ᵥ w) l =
      if laddr l = x then (1 / 2 : ℂ) * (w l - w (cflip n l)) else 0 := by
    intro x
    have h1 : reflProj (localE n) (localF n) x *ᵥ w =
        (1 / 2 : ℂ) • (localE n x *ᵥ w - localE n x *ᵥ (localF n *ᵥ w)) := by
      unfold reflProj; rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    have hF : (localF n *ᵥ w) l = w (cflip n l) := by
      unfold localF; rw [localOracle_apply]; simp
    have hE : ∀ u, (localE n x *ᵥ u) l = if laddr l = x then u l else 0 := fun u => by
      unfold localE; rw [Matrix.mulVec_diagonal]; split_ifs <;> simp
    rw [h1, Pi.smul_apply, Pi.sub_apply, hE, hE, hF, smul_eq_mul]
    by_cases hx : laddr l = x <;> simp [hx]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hproj, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : laddr l ∈ S
  · simp only [h, ↓reduceIte]; push_cast; ring
  · simp only [h, ↓reduceIte]; push_cast; ring

/-- Generic product of `m` pairwise-commuting projector resolutions of the identity. -/
private lemma prod_comm_resolutions {α : Type} [Fintype α] {d : ℕ} :
    ∀ (m : ℕ) (P : Fin m → α → Matrix (Fin d) (Fin d) ℂ),
      (∀ i o, (P i o)ᴴ = P i o) →
      (∀ i o, P i o * P i o = P i o) →
      (∀ i o o', o ≠ o' → P i o * P i o' = 0) →
      (∀ i, ∑ o, P i o = 1) →
      (∀ i j o o', i ≠ j → P i o * P j o' = P j o' * P i o) →
      let J : (Fin m → α) → Matrix (Fin d) (Fin d) ℂ :=
        fun f => (List.ofFn fun i => P i (f i)).prod
      (∀ f, (J f)ᴴ = J f) ∧
      (∀ f, J f * J f = J f) ∧
      (∀ f g, f ≠ g → J f * J g = 0) ∧
      (∑ f, J f = 1) ∧
      (∀ c : Fin m → α → ℂ,
        (List.ofFn fun i => ∑ o, c i o • P i o).prod =
          ∑ f : Fin m → α, (∏ i : Fin m, c i (f i)) • J f)
  | 0, P, _, _, _, _, _ => by
      dsimp only
      refine ⟨fun _ => by simp, fun _ => by simp, fun f g hne => absurd (Subsingleton.elim f g) hne,
        by simp, fun c => by simp⟩
  | m + 1, P, hsa, hid, horth, hsum, hcomm => by
      dsimp only
      let P' : Fin m → α → Matrix (Fin d) (Fin d) ℂ := fun i o => P i.succ o
      have ih := prod_comm_resolutions m P'
        (fun i => hsa i.succ) (fun i => hid i.succ) (fun i => horth i.succ)
        (fun i => hsum i.succ) (fun i j o o' hne => hcomm i.succ j.succ o o' (Fin.succ_injective _ |>.ne hne))
      dsimp only at ih
      obtain ⟨ih_sa, ih_id, ih_orth, ih_sum, ih_prod⟩ := ih
      have hcomm0 : ∀ (o : α) (g : Fin m → α),
          P 0 o * (List.ofFn fun i : Fin m => P i.succ (g i)).prod =
            (List.ofFn fun i : Fin m => P i.succ (g i)).prod * P 0 o := by
        intro o g
        have hpw : ∀ A ∈ (List.ofFn fun i : Fin m => P i.succ (g i)), Commute (P 0 o) A := by
          intro A hA
          rw [List.mem_ofFn] at hA
          obtain ⟨i, rfl⟩ := hA
          exact hcomm 0 i.succ o (g i) (Fin.succ_ne_zero i).symm
        exact (Commute.list_prod_right _ _ hpw).eq
      have hsplit : ∀ f : Fin (m + 1) → α,
          (List.ofFn fun i => P i (f i)).prod =
            P 0 (f 0) * (List.ofFn fun i : Fin m => P i.succ (f i.succ)).prod := by
        intro f; rw [List.ofFn_succ, List.prod_cons]
      let eCons : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
        { toFun := fun p => Fin.cons (α := fun _ => α) p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun p => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun f => funext (Fin.cases rfl fun _ => rfl) }
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro f
        rw [hsplit f, Matrix.conjTranspose_mul, ih_sa (fun i => f i.succ), hsa 0 (f 0)]
        exact (hcomm0 (f 0) (fun i => f i.succ)).symm
      · intro f
        set T := (List.ofFn fun i : Fin m => P i.succ (f i.succ)).prod
        rw [hsplit f]
        calc (P 0 (f 0) * T) * (P 0 (f 0) * T)
            = P 0 (f 0) * (T * P 0 (f 0)) * T := by simp only [Matrix.mul_assoc]
          _ = P 0 (f 0) * (P 0 (f 0) * T) * T := by rw [← hcomm0 (f 0) (fun i => f i.succ)]
          _ = (P 0 (f 0) * P 0 (f 0)) * (T * T) := by simp only [Matrix.mul_assoc]
          _ = P 0 (f 0) * T := by rw [hid 0 (f 0), ih_id (fun i => f i.succ)]
      · intro f g hne
        set Tf := (List.ofFn fun i : Fin m => P i.succ (f i.succ)).prod
        set Tg := (List.ofFn fun i : Fin m => P i.succ (g i.succ)).prod
        rw [hsplit f, hsplit g]
        have hre : (P 0 (f 0) * Tf) * (P 0 (g 0) * Tg) = (P 0 (f 0) * P 0 (g 0)) * (Tf * Tg) := by
          calc (P 0 (f 0) * Tf) * (P 0 (g 0) * Tg)
              = P 0 (f 0) * (Tf * P 0 (g 0)) * Tg := by simp only [Matrix.mul_assoc]
            _ = P 0 (f 0) * (P 0 (g 0) * Tf) * Tg := by rw [← hcomm0 (g 0) (fun i => f i.succ)]
            _ = (P 0 (f 0) * P 0 (g 0)) * (Tf * Tg) := by simp only [Matrix.mul_assoc]
        rw [hre]
        by_cases h0 : f 0 = g 0
        · have htl : (fun i : Fin m => f i.succ) ≠ (fun i : Fin m => g i.succ) := by
            intro heq; apply hne; ext i
            refine Fin.cases h0 (fun j => congrFun heq j) i
          rw [ih_orth _ _ htl, Matrix.mul_zero]
        · rw [horth 0 (f 0) (g 0) h0, Matrix.zero_mul]
      · have hsum_re : ∑ f : Fin (m + 1) → α, (List.ofFn fun i => P i (f i)).prod =
            ∑ a : α, ∑ g : Fin m → α,
              (List.ofFn fun i => P i (Fin.cons (α := fun _ => α) a g i)).prod := by
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eCons]
          rfl
        rw [hsum_re]
        calc ∑ a : α, ∑ g : Fin m → α,
              (List.ofFn fun i => P i (Fin.cons (α := fun _ => α) a g i)).prod
            = ∑ a : α, ∑ g : Fin m → α, P 0 a * (List.ofFn fun i : Fin m => P i.succ (g i)).prod := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => ?_
              rw [hsplit]; rfl
          _ = (∑ a : α, P 0 a) * ∑ g : Fin m → α, (List.ofFn fun i : Fin m => P i.succ (g i)).prod := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          _ = 1 := by rw [hsum 0, ih_sum, Matrix.one_mul]
      · intro c
        rw [List.ofFn_succ, List.prod_cons, ih_prod (fun i => c i.succ)]
        have hsum_re :
            ∑ f : Fin (m + 1) → α, (∏ i : Fin (m + 1), c i (f i)) • (List.ofFn fun i => P i (f i)).prod =
            ∑ a : α, ∑ g : Fin m → α,
              (∏ i : Fin (m + 1), c i (Fin.cons (α := fun _ => α) a g i)) •
                (List.ofFn fun i => P i (Fin.cons (α := fun _ => α) a g i)).prod := by
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eCons]
          rfl
        rw [hsum_re, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ, hsplit]
        rfl

/-- Subset of addresses queried an odd number of times by the slot-outcome tuple `f`. -/
private def oddSet {n m : ℕ} (f : Fin m → Option (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun x => Odd (Finset.univ.filter fun i : Fin m => f i = some x).card

private lemma oddSet_card_le {n m : ℕ} (f : Fin m → Option (Fin (2 ^ n))) :
    (oddSet f).card ≤ m := by
  have hsub : oddSet f ⊆ Finset.univ.biUnion (fun i : Fin m => (f i).toFinset) := by
    intro x hx
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hpos : 0 < (Finset.univ.filter fun i : Fin m => f i = some x).card := by
      rcases hx with ⟨r, hr⟩; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by simp [hi]⟩
  calc (oddSet f).card
      ≤ (Finset.univ.biUnion (fun i : Fin m => (f i).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin m, (f i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by cases f i <;> simp
    _ = m := by simp

private lemma prod_localSign_eq_oddSet {n m : ℕ} (f : Fin m → Option (Fin (2 ^ n)))
    (S : Finset (Fin (2 ^ n))) :
    ∏ i : Fin m, localSign (f i) S = (-1 : ℝ) ^ (S ∩ oddSet f).card := by
  have hpow : ∀ i : Fin m, localSign (f i) S = (-1 : ℝ) ^ (if ∃ x ∈ S, f i = some x then 1 else 0) := by
    intro i
    cases hfi : f i with
    | none => simp [localSign]
    | some x =>
      by_cases hxS : x ∈ S
      · simp [localSign, hxS]
      · simp [localSign, hxS]
  have hprod1 : ∏ i : Fin m, localSign (f i) S =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m => ∃ x ∈ S, f i = some x).card := by
    simp_rw [hpow]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_boole, Nat.cast_id]
  have hbi : (Finset.univ.filter fun i : Fin m => ∃ x ∈ S, f i = some x) =
      S.biUnion (fun x => Finset.univ.filter fun i : Fin m => f i = some x) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin (2 ^ n)))
      (fun x => Finset.univ.filter fun i : Fin m => f i = some x) := by
    intro x _ y _ hxy
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hxy (Option.some.inj (hi1.symm.trans hi2))
  rw [hprod1, hbi, Finset.card_biUnion hdisj, ← Finset.prod_pow_eq_pow_sum]
  have hterm : ∀ x ∈ S,
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin m => f i = some x).card =
      (-1 : ℝ) ^ (if x ∈ oddSet f then 1 else 0) := by
    intro x _
    by_cases ho : Odd (Finset.univ.filter fun i : Fin m => f i = some x).card
    · have hmem : x ∈ oddSet f := by simp [oddSet, ho]
      simp only [hmem, ↓reduceIte, pow_one, ho.neg_one_pow]
    · have hmem : x ∉ oddSet f := by simp [oddSet, ho]
      have hev : Even (Finset.univ.filter fun i : Fin m => f i = some x).card :=
        Nat.not_odd_iff_even.mp ho
      simp only [hmem, ↓reduceIte, pow_zero, hev.neg_one_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, Finset.sum_boole, Nat.cast_id]
  rfl

private abbrev slotRegG {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q) (i : Fin m) :
    QRegister (n + 1) Q :=
  r.compose (QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt]))

private lemma slot_disjointG {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q) {i j : Fin m}
    (hij : i < j) : (slotRegG r i).DisjointWires (slotRegG r j) := by
  have hij' : i.val < j.val := hij
  have h : (i.val + 1) * (n + 1) ≤ j.val * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hij')
  exact QRegister.slice_disjoint_of_le r (i.val * (n + 1)) (n + 1) (j.val * (n + 1)) (n + 1)
    (by nlinarith [i.isLt]) (by nlinarith [j.isLt]) (by nlinarith [h])

private lemma embed_list_prodG {k Q : ℕ} (r : QRegister k Q) (l : List (Unitary (2 ^ k))) :
    (r.embedUnitary l.prod).1 = (l.map fun U => r.embedMatrix U.1).prod := by
  induction l with
  | nil => rw [List.prod_nil, QRegister.embedUnitary_one, List.map_nil, List.prod_nil]; rfl
  | cons U t ih => rw [List.prod_cons, QRegister.embedUnitary_mul, List.map_cons, List.prod_cons, ← ih]; rfl

private lemma oracle_val_listG {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q)
    (S : Finset (Fin (2 ^ n))) :
    (r.embedUnitary (groverParallelMarkingOracle m S)).1 =
      (List.ofFn fun i : Fin m => (slotRegG r i).embedMatrix (groverSetMarkingOracle S).1).prod := by
  unfold groverParallelMarkingOracle
  rw [embed_list_prodG, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  exact (congrArg Subtype.val (QRegister.embedUnitary_compose r
    (QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt]))
    (groverSetMarkingOracle S))).symm

/-- **Non-decomposed `m`-slot oracle drop theorem (`hH_multi_nondecomp`):**
Replaces Marlon's telescoping `hH_tel` (which loses a factor of `m`) with an exact simultaneous
product resolution across all `m` disjoint oracle slots: if `HY Y (fun S => (-1)^|S ∩ B|)` holds
for every `B` with `B.card ≤ m`, then ONE `m`-slot oracle call drops `gramY Y` by at most
`∑ S, nsq (v S)` (with NO factor of `m`!). -/
theorem hH_multi_nondecomp {n m k Q : ℕ} (Y : KSet n k → KSet n k → ℝ)
    (hY : ∀ B : Finset (Fin (2 ^ n)), B.card ≤ m →
      HY (d := 2 ^ Q) Y (fun S => (-1 : ℝ) ^ (S.1 ∩ B).card))
    (c : ℕ) (r : QRegister ((n + 1) * m) Q) (v : KSet n k → Fin (2 ^ Q) → ℂ) :
    gramY Y v - gramY Y (fun S => GK n m k Q S c r *ᵥ v S) ≤ ∑ S, nsq (v S) := by
  obtain ⟨hl_sa, hl_id, hl_orth, hl_sum⟩ := localP_props n
  let P : Fin m → Option (Fin (2 ^ n)) → Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
    fun i o => (slotRegG r i).embedMatrix (localP n o)
  have hPsa : ∀ i o, (P i o)ᴴ = P i o := fun i o => by
    simp only [P, ← QRegister.embedMatrix_conjTranspose, hl_sa]
  have hPid : ∀ i o, P i o * P i o = P i o := fun i o => by
    simp only [P, ← QRegister.embedMatrix_mul, hl_id]
  have hPorth : ∀ i o o', o ≠ o' → P i o * P i o' = 0 := fun i o o' hne => by
    simp only [P, ← QRegister.embedMatrix_mul, hl_orth o o' hne, QRegister.embedMatrix_zero]
  have hPsum : ∀ i, ∑ o, P i o = 1 := fun i => by
    simp only [P, ← QRegister.embedMatrix_sum, hl_sum, QRegister.embedMatrix_one]
  have hPcomm : ∀ i j o o', i ≠ j → P i o * P j o' = P j o' * P i o := by
    intro i j o o' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact QRegister.embedMatrix_comm_of_disjoint _ _ (slot_disjointG r hlt) _ _
    · exact (QRegister.embedMatrix_comm_of_disjoint _ _ (slot_disjointG r hgt) _ _).symm
  obtain ⟨hJsa, hJid, hJorth, hJsum, hJprod⟩ :=
    prod_comm_resolutions m P hPsa hPid hPorth hPsum hPcomm
  refine hH_of_split (κ := Fin m → Option (Fin (2 ^ n))) Y
    (fun S => GK n m k Q S c r)
    (fun f => (List.ofFn fun i => P i (f i)).prod)
    (fun f S => (-1 : ℝ) ^ (S.1 ∩ oddSet f).card)
    hJsa hJid hJorth hJsum ?_ ?_ v
  · intro S
    show (r.embedUnitary (groverParallelMarkingOracle m S.1)).1 = _
    rw [oracle_val_listG]
    have hslot : (fun i : Fin m => (slotRegG r i).embedMatrix (groverSetMarkingOracle S.1).1) =
        fun i : Fin m => ∑ o : Option (Fin (2 ^ n)), ((localSign o S.1 : ℝ) : ℂ) • P i o := by
      funext i
      rw [localOracle_eq_sum S.1, QRegister.embedMatrix_sum]
      refine Finset.sum_congr rfl fun o _ => QRegister.embedMatrix_smul _ _ _
    rw [hslot, hJprod]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    rw [← Complex.ofReal_prod, prod_localSign_eq_oddSet f S.1]
  · intro f
    exact hY (oddSet f) (oddSet_card_le f)

/-! ### 2. L2-to-quadratic-form bridge & Master Unconditional Theorem against `SolvesFindAll` -/

/-- Exact identity relating `tridiagQuad` to the inner product with `tridiagApply`. -/
lemma tridiagQuad_eq_inner (L : ℕ) (y : ℕ → ℝ) (x : Fin (L + 1) → ℝ) :
    JointFindAllCore.tridiagQuad L y x =
      ∑ i : Fin (L + 1), x i * JointFindAllCore.tridiagApply L y x i := by
  unfold JointFindAllCore.tridiagApply JointFindAllCore.tridiagQuad
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 :
      ∑ i : Fin (L + 1), x i * (if h : 0 < i.val then y (i.val - 1) * x ⟨i.val - 1, by omega⟩ else 0) =
      ∑ t : Fin L, y t.val * x ⟨t.val, by omega⟩ * x ⟨t.val + 1, by omega⟩ := by
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_irrefl, mul_zero, add_zero]
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 : t < L := Finset.mem_range.mp ht
    have hts : t + 1 < L + 1 := by omega
    simp only [ht1, hts, ↓reduceDIte, Nat.add_sub_cancel]; ring
  have h2 :
      ∑ i : Fin (L + 1), x i * (if h : i.val < L then y i.val * x ⟨i.val + 1, by omega⟩ else 0) =
      ∑ t : Fin L, y t.val * x ⟨t.val, by omega⟩ * x ⟨t.val + 1, by omega⟩ := by
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
    simp only [Nat.lt_succ_self, ↓reduceDIte, lt_irrefl, mul_zero, add_zero]
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1 : t < L := Finset.mem_range.mp ht
    have ht2 : t < L + 1 := by omega
    simp only [ht1, ht2, ↓reduceDIte]; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- L2 operator-norm bound implies quadratic-form bound for `tridiagQuad` via Cauchy–Schwarz. -/
theorem tridiagQuad_le_of_l2 (L : ℕ) (y : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hl2 : ∀ x : Fin (L + 1) → ℝ,
      JointFindAllCore.sqNorm (JointFindAllCore.tridiagApply L y x) ≤ M ^ 2 * JointFindAllCore.sqNorm x)
    (x : Fin (L + 1) → ℝ) :
    |JointFindAllCore.tridiagQuad L y x| ≤ M * JointFindAllCore.sqNorm x := by
  rw [tridiagQuad_eq_inner]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L + 1))) x
    (JointFindAllCore.tridiagApply L y x)
  have hsqx : 0 ≤ JointFindAllCore.sqNorm x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |∑ i : Fin (L + 1), x i * JointFindAllCore.tridiagApply L y x i| ^ 2 ≤
      (M * JointFindAllCore.sqNorm x) ^ 2 := by
    rw [sq_abs]
    calc (∑ i : Fin (L + 1), x i * JointFindAllCore.tridiagApply L y x i) ^ 2
        ≤ JointFindAllCore.sqNorm x * JointFindAllCore.sqNorm (JointFindAllCore.tridiagApply L y x) := hcs
      _ ≤ JointFindAllCore.sqNorm x * (M ^ 2 * JointFindAllCore.sqNorm x) :=
          mul_le_mul_of_nonneg_left (hl2 x) hsqx
      _ = (M * JointFindAllCore.sqNorm x) ^ 2 := by ring
  nlinarith [abs_nonneg (∑ i : Fin (L + 1), x i * JointFindAllCore.tridiagApply L y x i),
    mul_nonneg hM hsqx]

private lemma harm_posG {k : ℕ} (hk : 1 ≤ k) : 0 < groverHarmonicSqrtSum k := by
  unfold groverHarmonicSqrtSum
  apply Finset.sum_pos
  · intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have : (0 : ℝ) < r := by exact_mod_cast hr1
    positivity
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hk⟩⟩

/-- **MASTER UNCONDITIONAL END-TO-END THEOREM (`relCost_floor_general_johnson`):**
For EVERY `F : FindAllFiller` satisfying Google's `SolvesFindAll F`, EVERY `(m, k)` with
`1 ≤ m`, `1 ≤ k`, `F.cells m k = true`, and EVERY nonnegative weight sequence `c : ℕ → ℝ`
such that every limiting shifted tridiagonal block `b < k` has quadratic-form norm `≤ 1`:
  `(∑ r ∈ Finset.range k, c r / (2 * √(k - r))) / ((π / 4) * groverHarmonicSqrtSum k / √m) ≤ F.relCost m k`.
Zero finite-`N` caveats! Works uniformly across the ENTIRE 110-cell open `(m, k)` grid! -/
theorem relCost_floor_general_johnson (F : FindAllFiller) (hF : SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true)
    (c : ℕ → ℝ) (hc : ∀ r < k, 0 ≤ c r)
    (hnorm : ∀ b < k, ∀ z : Fin (min m (k - b) + 1) → ℝ,
      |JointFindAllCore.tridiagQuad (min m (k - b))
        (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z| ≤
      JointFindAllCore.sqNorm z) :
    (∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r))) /
      ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ)) ≤
    (F.relCost m k : ℝ) := by
  obtain ⟨hcor, hcost⟩ := hF
  obtain ⟨n₀, hn₀⟩ := hcost hcell
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hH : 0 < groverHarmonicSqrtSum (k' + 1) := harm_posG hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  set denom : ℝ := (Real.pi / 4) * groverHarmonicSqrtSum (k' + 1) / Real.sqrt (m : ℝ) with hdenom
  have hdenom_pos : 0 < denom := by positivity
  set obj : ℝ := ∑ r ∈ Finset.range (k' + 1), c r / (2 * Real.sqrt (((k' + 1 : ℕ) : ℝ) - r)) with hobj
  have hobj_nn : 0 ≤ obj := Finset.sum_nonneg fun r hr => div_nonneg (hc r (Finset.mem_range.mp hr)) (by positivity)
  set L : ℝ := obj / denom with hL
  set r : ℝ := ((F.relCost m (k' + 1) : ℚ≥0) : ℝ) with hr
  have hr_nn : 0 ≤ r := NNRat.cast_nonneg _
  refine JointFindAllCore.asymptotic_relCost_le_of_eps L r fun ε hε => ?_
  by_cases hL0 : L ≤ 0
  · linarith
  push Not at hL0
  -- Choose strict slack δ ∈ (0, 1/2] with δ * L ≤ ε / 2, and scale c' = (1 - δ) * c
  set δ : ℝ := min (1 / 2) (ε / (2 * L)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ * L ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * L) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 hL0.le
    have h2 : ε / (2 * L) * L = ε / 2 := by field_simp [hL0.ne']
    linarith
  let c' : ℕ → ℝ := fun i => (1 - δ) * c i
  have hc' : ∀ i < k' + 1, 0 ≤ c' i := fun i hi => mul_nonneg (by linarith) (hc i hi)
  have hblock' : ∀ b < k' + 1, ∀ z : Fin (min m (k' + 1 - b) + 1) → ℝ,
      |JointFindAllCore.tridiagQuad (min m (k' + 1 - b))
        (fun t => c' (b + t) * JointFindAllCore.spinWeight m t) z| ≤
      (1 - δ) * JointFindAllCore.sqNorm z := by
    intro b hb z
    have hscale :
        JointFindAllCore.tridiagQuad (min m (k' + 1 - b))
          (fun t => c' (b + t) * JointFindAllCore.spinWeight m t) z =
        (1 - δ) * JointFindAllCore.tridiagQuad (min m (k' + 1 - b))
          (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z := by
      unfold JointFindAllCore.tridiagQuad
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by simp only [c']; ring
    rw [hscale, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ)]
    exact mul_le_mul_of_nonneg_left (hnorm b hb z) (by linarith)
  -- Invoke our master finite-N block theorem YpotC_HY_general!
  obtain ⟨N₀, hN₀⟩ := YpotC_HY_general m k' c' δ hc' hδ0 hblock'
  -- Pick a single n large enough so 2^n ≥ max N₀ (4*(k'+1)) and 4*(k'+1)*L / 2^n ≤ ε/2
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (8 * ((k' + 1 : ℕ) : ℝ) * L / ε)
  set n : ℕ := max (max n₀ (max N₀ (4 * (k' + 1)))) (max M₁ 1)
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_N0 : N₀ ≤ 2 ^ n := by
    have h1 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact h1.trans (Nat.lt_two_pow_self.le)
  have hn_4k : 4 * (k' + 1) ≤ 2 ^ n := by
    have h1 : 4 * (k' + 1) ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact h1.trans (Nat.lt_two_pow_self.le)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hkN : k' + 1 ≤ 2 ^ n := by omega
  have h2N : 2 * (k' + 1) ≤ 2 ^ n := by omega
  -- Apply Google's SolvesFindAll + fa_floor_core_m + hH_multi_nondecomp + YpotC_sum + FLC_lower!
  have hbound := hn₀ n hn_n0 hkN
  have hmeets : MeetsFindAllSpec (k' + 1) (F.circuit n m (k' + 1)) :=
    fun S hS => hcor hn1 hcell hkN hS
  have hHY_n : ∀ B : Finset (Fin (2 ^ n)), B.card ≤ m →
      HY (d := 2 ^ (F.qubits n m (k' + 1)))
        (fun S S' => YpotC (Fin (2 ^ n)) k' c' (kEquiv n (k' + 1) S) (kEquiv n (k' + 1) S'))
        (fun S => (-1 : ℝ) ^ (S.1 ∩ B).card) := by
    intro B hB
    have hraw := hN₀ (Fin (2 ^ n)) (by rw [Fintype.card_fin]; exact hn_N0) B hB (2 ^ (F.qubits n m (k' + 1)))
    have hre := HY_reindex (d := 2 ^ (F.qubits n m (k' + 1))) (kEquiv n (k' + 1))
      (YpotC (Fin (2 ^ n)) k' c') (signB B) hraw
    exact hre
  have hcore := fa_floor_core_m (n := n) (m := m) (k := k' + 1) (Q := F.qubits n m (k' + 1))
    hk hkN (F.circuit n m (k' + 1)) hmeets
    (fun S S' => YpotC (Fin (2 ^ n)) k' c' (kEquiv n (k' + 1) S) (kEquiv n (k' + 1) S'))
    (fun i reg v => hH_multi_nondecomp _ hHY_n i reg v)
    (fun S => le_of_eq (YpotC_diag _ _ _ _))
    (r * vanillaFindAllCost n m (k' + 1)) hbound
  have hsum_eq :
      ∑ S : KSet n (k' + 1), ∑ S' : KSet n (k' + 1),
        YpotC (Fin (2 ^ n)) k' c' (kEquiv n (k' + 1) S) (kEquiv n (k' + 1) S') =
      ∑ T, ∑ T', YpotC (Fin (2 ^ n)) k' c' T T' :=
    (Finset.sum_congr rfl fun S _ => Equiv.sum_comp (kEquiv n (k' + 1)) (fun T' => _)).trans
      (Equiv.sum_comp (kEquiv n (k' + 1)) (fun T => ∑ T', _))
  rw [hsum_eq, YpotC_sum (Fin (2 ^ n)) k' c' (by rw [Fintype.card_fin]; exact h2N),
    Fintype.card_fin] at hcore
  have hch_pos : (0 : ℝ) < ((2 ^ n).choose (k' + 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos hkN
  have hFLC_le : FLC (2 ^ n) k' c' ≤ r * vanillaFindAllCost n m (k' + 1) :=
    le_of_mul_le_mul_left hcore hch_pos
  have hlow := FLC_lower (2 ^ n) (k' + 1) c' hk hn_4k hc'
  rw [Nat.add_sub_cancel] at hlow
  have hobj' :
      ∑ i ∈ Finset.range (k' + 1), c' i / (2 * Real.sqrt (((k' + 1 : ℕ) : ℝ) - i)) =
      (1 - δ) * obj := by
    simp only [c', obj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hobj'] at hlow
  have hNR : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hsqN : 0 < Real.sqrt (((2 ^ n : ℕ) : ℝ)) := Real.sqrt_pos.mpr hNR
  have hcast : (((2 ^ n : ℕ)) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have hvan : vanillaFindAllCost n m (k' + 1) = denom * Real.sqrt (((2 ^ n : ℕ) : ℝ)) := by
    unfold vanillaFindAllCost
    rw [hdenom, Real.sqrt_div' _ hmR.le, hcast]
    field_simp [hsm.ne']
  have hineq1 :
      (1 - 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * ((1 - δ) * obj) *
        Real.sqrt (((2 ^ n : ℕ) : ℝ)) ≤
      (r * denom) * Real.sqrt (((2 ^ n : ℕ) : ℝ)) := by
    calc _ ≤ FLC (2 ^ n) k' c' := hlow
      _ ≤ r * vanillaFindAllCost n m (k' + 1) := hFLC_le
      _ = (r * denom) * Real.sqrt (((2 ^ n : ℕ) : ℝ)) := by rw [hvan]; ring
  have hineq2 := le_of_mul_le_mul_right hineq1 hsqN
  have hineq3 : (1 - 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 - δ) * L ≤ r := by
    have hdiv := div_le_div_of_nonneg_right hineq2 hdenom_pos.le
    have h1 : (r * denom) / denom = r := mul_div_cancel_right₀ r hdenom_pos.ne'
    have h2 : (1 - 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * ((1 - δ) * obj) / denom =
        (1 - 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 - δ) * L := by
      simp only [L]; ring
    linarith
  have htail : 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) * L ≤ ε / 2 := by
    have hMn : (M₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have hn2 : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    have hbig : 8 * ((k' + 1 : ℕ) : ℝ) * L / ε < ((2 ^ n : ℕ) : ℝ) := by linarith
    rw [div_lt_iff₀ hε] at hbig
    have hdiv : 4 * ((k' + 1 : ℕ) : ℝ) * L / ((2 ^ n : ℕ) : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hNR]; linarith
    have heq : 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) * L =
        4 * ((k' + 1 : ℕ) : ℝ) * L / ((2 ^ n : ℕ) : ℝ) := by ring
    linarith
  have hprod_ge : L - ε ≤ (1 - 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (1 - δ) * L := by
    have hnn : 0 ≤ 4 * ((k' + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) * (δ * L) := by positivity
    nlinarith [hδ_eps, htail]
  linarith

/-! ### 3. Unconditional Corollaries Directly Against Google's `SolvesFindAll` -/

/-- **Generic zero-sqrt rational Schur corollary for ANY cell `(m, k)` on the entire 110-cell grid:**
Given rational primal weights `c ≥ 0` on `r < k` and rational Schur multipliers `μ b t > 0`
satisfying the purely rational row bounds `≤ 1` on every block `b < k`, the resulting `relCost`
floor holds unconditionally for every `SolvesFindAll` filler! -/
theorem relCost_floor_rational_schur (F : FindAllFiller) (hF : SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true)
    (c : ℕ → ℝ) (hc : ∀ r < k, 0 ≤ c r)
    (μ : ℕ → ℕ → ℝ) (hμ : ∀ b < k, ∀ t < min m (k - b), 0 < μ b t)
    (hrow : ∀ b < k, ∀ i : Fin (min m (k - b) + 1),
      (if 0 < i.val then |c (b + (i.val - 1))| * (i.val : ℝ) / μ b (i.val - 1) else 0) +
      (if i.val < min m (k - b) then |c (b + i.val)| * ((m - i.val : ℕ) : ℝ) * μ b i.val else 0) ≤ 1) :
    (∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r))) /
      ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ)) ≤
    (F.relCost m k : ℝ) := by
  refine relCost_floor_general_johnson F hF m k hm hk hcell c hc fun b hb z => ?_
  have hl2 : ∀ x : Fin (min m (k - b) + 1) → ℝ,
      JointFindAllCore.sqNorm
        (JointFindAllCore.tridiagApply (min m (k - b))
          (fun t => c (b + t) * JointFindAllCore.spinWeight m t) x) ≤
      1 ^ 2 * JointFindAllCore.sqNorm x := by
    intro x
    exact JointFindAllCore.rational_schur_tridiag_l2 (min_le_left m (k - b)) b c (μ b) 1
      (by norm_num) (hμ b hb) (hrow b hb) x
  simpa using tridiagQuad_le_of_l2 (min m (k - b))
    (fun t => c (b + t) * JointFindAllCore.spinWeight m t) 1 (by norm_num) hl2 z

/-- **Zero-sqrt, division-free rational pivot certificate for tridiagonal quadratic forms:**
If `p 0 ≤ M`, `p t > 0` for `t < L`, `0 ≤ p L`, and `(y t)^2 ≤ p t * (M - p (t + 1))` for all `t < L`,
then `|tridiagQuad L y z| ≤ M * sqNorm z` for every `z : Fin (L + 1) → ℝ`.
Avoids both square roots and zero-division pathologies. -/
theorem tridiagQuad_abs_le_of_pivot (L : ℕ) (y p : ℕ → ℝ) (M : ℝ)
    (hp0 : p 0 ≤ M) (hp_pos : ∀ t < L, 0 < p t) (hpL : 0 ≤ p L)
    (hstep : ∀ t < L, (y t) ^ 2 ≤ p t * (M - p (t + 1)))
    (z : Fin (L + 1) → ℝ) :
    |JointFindAllCore.tridiagQuad L y z| ≤ M * JointFindAllCore.sqNorm z := by
  have hupper : ∀ u : Fin (L + 1) → ℝ, JointFindAllCore.tridiagQuad L y u ≤ M * JointFindAllCore.sqNorm u := by
    intro u
    have hnonneg :
        0 ≤ (∑ t : Fin L,
              p t.val * (u ⟨t.val, by omega⟩ - (y t.val / p t.val) * u ⟨t.val + 1, by omega⟩) ^ 2) +
            p L * (u ⟨L, Nat.lt_succ_self L⟩) ^ 2 := by
      refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) (mul_nonneg hpL (sq_nonneg _))
      exact mul_nonneg (hp_pos t.val t.isLt).le (sq_nonneg _)
    -- Expand each square: p t * u_t^2 - 2 y t u_t u_{t+1} + (y t^2 / p t) * u_{t+1}^2
    have hexp :
        ∑ t : Fin L,
          p t.val * (u ⟨t.val, by omega⟩ - (y t.val / p t.val) * u ⟨t.val + 1, by omega⟩) ^ 2 =
        (∑ t : Fin L, p t.val * (u ⟨t.val, by omega⟩) ^ 2) -
        (∑ t : Fin L, 2 * y t.val * u ⟨t.val, by omega⟩ * u ⟨t.val + 1, by omega⟩) +
        (∑ t : Fin L, ((y t.val) ^ 2 / p t.val) * (u ⟨t.val + 1, by omega⟩) ^ 2) := by
      have hterm : ∀ t : Fin L,
          p t.val * (u ⟨t.val, by omega⟩ - (y t.val / p t.val) * u ⟨t.val + 1, by omega⟩) ^ 2 =
          p t.val * (u ⟨t.val, by omega⟩) ^ 2 -
          2 * y t.val * u ⟨t.val, by omega⟩ * u ⟨t.val + 1, by omega⟩ +
          ((y t.val) ^ 2 / p t.val) * (u ⟨t.val + 1, by omega⟩) ^ 2 := by
        intro t
        have hpt : p t.val ≠ 0 := (hp_pos t.val t.isLt).ne'
        field_simp [hpt]; ring
      rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdiag_le :
        (∑ t : Fin L, p t.val * (u ⟨t.val, by omega⟩) ^ 2) +
        p L * (u ⟨L, Nat.lt_succ_self L⟩) ^ 2 +
        (∑ t : Fin L, ((y t.val) ^ 2 / p t.val) * (u ⟨t.val + 1, by omega⟩) ^ 2) ≤
        M * JointFindAllCore.sqNorm u := by
      have hA :
          (∑ t : Fin L, p t.val * (u ⟨t.val, by omega⟩) ^ 2) + p L * (u ⟨L, Nat.lt_succ_self L⟩) ^ 2 =
          p 0 * (u ⟨0, Nat.succ_pos L⟩) ^ 2 +
          ∑ t : Fin L, p (t.val + 1) * (u ⟨t.val + 1, by omega⟩) ^ 2 := by
        have h1 :
            (∑ t : Fin L, p t.val * (u ⟨t.val, by omega⟩) ^ 2) + p L * (u ⟨L, Nat.lt_succ_self L⟩) ^ 2 =
            ∑ i : Fin (L + 1), p i.val * (u i) ^ 2 := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have h2 :
            p 0 * (u ⟨0, Nat.succ_pos L⟩) ^ 2 +
              ∑ t : Fin L, p (t.val + 1) * (u ⟨t.val + 1, by omega⟩) ^ 2 =
            ∑ i : Fin (L + 1), p i.val * (u i) ^ 2 := by
          rw [Fin.sum_univ_succ]
          rfl
        exact h1.trans h2.symm
      have hsq :
          M * JointFindAllCore.sqNorm u =
          M * (u ⟨0, Nat.succ_pos L⟩) ^ 2 +
          ∑ t : Fin L, M * (u ⟨t.val + 1, by omega⟩) ^ 2 := by
        unfold JointFindAllCore.sqNorm
        rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
        rfl
      rw [hA, add_assoc, ← Finset.sum_add_distrib, hsq]
      refine add_le_add (mul_le_mul_of_nonneg_right hp0 (sq_nonneg _)) ?_
      refine Finset.sum_le_sum fun t _ => ?_
      have hpt : 0 < p t.val := hp_pos t.val t.isLt
      have hcomb : p (t.val + 1) + (y t.val) ^ 2 / p t.val ≤ M := by
        have hdiv : (y t.val) ^ 2 / p t.val ≤ M - p (t.val + 1) :=
          (div_le_iff₀ hpt).mpr (by linarith [hstep t.val t.isLt])
        linarith
      calc p (t.val + 1) * (u ⟨t.val + 1, by omega⟩) ^ 2 +
            ((y t.val) ^ 2 / p t.val) * (u ⟨t.val + 1, by omega⟩) ^ 2
          = (p (t.val + 1) + (y t.val) ^ 2 / p t.val) * (u ⟨t.val + 1, by omega⟩) ^ 2 := by ring
        _ ≤ M * (u ⟨t.val + 1, by omega⟩) ^ 2 := mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
    rw [hexp] at hnonneg
    change (∑ t : Fin L, 2 * y t.val * u ⟨t.val, by omega⟩ * u ⟨t.val + 1, by omega⟩) ≤ _
    linarith
  have h1 := hupper z
  let z' : Fin (L + 1) → ℝ := fun i => (-1 : ℝ) ^ i.val * z i
  have h2 := hupper z'
  have hsq' : JointFindAllCore.sqNorm z' = JointFindAllCore.sqNorm z := by
    unfold JointFindAllCore.sqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z', mul_pow]
    have hpow : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow, one_mul]
  have hquad' : JointFindAllCore.tridiagQuad L y z' = -JointFindAllCore.tridiagQuad L y z := by
    unfold JointFindAllCore.tridiagQuad
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [z']
    have hpow : (-1 : ℝ) ^ t.val * (-1 : ℝ) ^ (t.val + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    calc 2 * y t.val * ((-1 : ℝ) ^ t.val * z ⟨t.val, by omega⟩) *
          ((-1 : ℝ) ^ (t.val + 1) * z ⟨t.val + 1, by omega⟩)
        = ((-1 : ℝ) ^ t.val * (-1 : ℝ) ^ (t.val + 1)) *
          (2 * y t.val * z ⟨t.val, by omega⟩ * z ⟨t.val + 1, by omega⟩) := by ring
      _ = -(2 * y t.val * z ⟨t.val, by omega⟩ * z ⟨t.val + 1, by omega⟩) := by rw [hpow]; ring
  rw [hsq', hquad'] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Zero-sqrt, division-free rational pivot corollary directly against Google's `SolvesFindAll`:**
For any cell `(m, k)`, nonnegative weights `c` on `r < k`, common scaling bound `M > 0`, and
blockwise rational pivot lower bounds `p b t` satisfying `p b 0 ≤ M`, `p b t > 0` (`t < L_b`),
`0 ≤ p b L_b`, and `(c (b + t))^2 * (t + 1) * (m - t) ≤ p b t * (M - p b (t + 1))`:
  `(∑ r < k, c r / (2 √(k - r))) / (M * ((π / 4) * groverHarmonicSqrtSum k / √m)) ≤ F.relCost m k`. -/
theorem relCost_floor_rational_pivot (F : FindAllFiller) (hF : SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hcell : F.cells m k = true)
    (c : ℕ → ℝ) (hc : ∀ r < k, 0 ≤ c r) (M : ℝ) (hM : 0 < M)
    (p : ℕ → ℕ → ℝ)
    (hp0 : ∀ b < k, p b 0 ≤ M)
    (hp_pos : ∀ b < k, ∀ t < min m (k - b), 0 < p b t)
    (hpL : ∀ b < k, 0 ≤ p b (min m (k - b)))
    (hstep : ∀ b < k, ∀ t < min m (k - b),
      (c (b + t)) ^ 2 * (((t + 1 : ℕ) : ℝ) * ((m - t : ℕ) : ℝ)) ≤
        p b t * (M - p b (t + 1))) :
    (∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r))) /
      (M * ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ))) ≤
    (F.relCost m k : ℝ) := by
  let c' : ℕ → ℝ := fun r => c r / M
  have hc' : ∀ r < k, 0 ≤ c' r := fun r hr => div_nonneg (hc r hr) hM.le
  have hgen := relCost_floor_general_johnson F hF m k hm hk hcell c' hc' fun b hb z => by
    have hscale :
        JointFindAllCore.tridiagQuad (min m (k - b))
          (fun t => c' (b + t) * JointFindAllCore.spinWeight m t) z =
        (1 / M) * JointFindAllCore.tridiagQuad (min m (k - b))
          (fun t => c (b + t) * JointFindAllCore.spinWeight m t) z := by
      unfold JointFindAllCore.tridiagQuad
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by simp only [c']; ring
    rw [hscale, abs_mul, abs_of_pos (one_div_pos.mpr hM)]
    have hpiv := tridiagQuad_abs_le_of_pivot (min m (k - b))
      (fun t => c (b + t) * JointFindAllCore.spinWeight m t) (p b) M
      (hp0 b hb) (hp_pos b hb) (hpL b hb)
      (fun t ht => by
        have hsq : (c (b + t) * JointFindAllCore.spinWeight m t) ^ 2 =
            (c (b + t)) ^ 2 * (((t + 1 : ℕ) : ℝ) * ((m - t : ℕ) : ℝ)) := by
          rw [mul_pow]
          congr 1
          unfold JointFindAllCore.spinWeight
          exact Real.sq_sqrt (by positivity)
        rw [hsq]
        exact hstep b hb t ht) z
    have h1 := mul_le_mul_of_nonneg_left hpiv (one_div_pos.mpr hM).le
    have hcancel : (1 / M) * (M * JointFindAllCore.sqNorm z) = JointFindAllCore.sqNorm z := by
      field_simp [hM.ne']
    linarith
  have hsum_eq :
      (∑ r ∈ Finset.range k, c' r / (2 * Real.sqrt ((k : ℝ) - r))) /
        ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ)) =
      (∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r))) /
        (M * ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ))) := by
    have hnum :
        ∑ r ∈ Finset.range k, c' r / (2 * Real.sqrt ((k : ℝ) - r)) =
        (∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r))) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by simp only [c']; ring
    rw [hnum, div_div, mul_comm M]
  rw [hsum_eq] at hgen
  exact hgen

/-- **Strict-generalization regression theorem (`relCost_floor_allC_from_general`):**
Derives Moenius's exact `RelCostFloorAllC` (`(2 / π) / √m ≤ F.relCost m k`) in ~15 lines
directly from `relCost_floor_rational_schur` with constant weights `c ≡ 1 / m` and `μ ≡ 1`! -/
theorem relCost_floor_allC_from_general : RelCostFloorAllC := by
  intro F hF m k hm hk hcell
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hgen := relCost_floor_rational_schur F hF m k hm hk hcell
    (fun _ => (1 : ℝ) / (m : ℝ)) (fun _ _ => by positivity)
    (fun _ _ => 1) (fun _ _ _ _ => by norm_num) fun b _ i => by
      have hi_le : i.val ≤ m := le_trans (Nat.le_of_lt_succ i.isLt) (min_le_left m (k - b))
      have habs : |(1 : ℝ) / (m : ℝ)| = 1 / (m : ℝ) := abs_of_pos (one_div_pos.mpr hmR)
      simp only [habs, div_one, mul_one]
      have h1 : (if 0 < i.val then (1 : ℝ) / (m : ℝ) * (i.val : ℝ) else 0) ≤
          (i.val : ℝ) / (m : ℝ) := by
        split_ifs
        · ring_nf; exact le_rfl
        · positivity
      have h2 : (if i.val < min m (k - b) then (1 : ℝ) / (m : ℝ) * ((m - i.val : ℕ) : ℝ) else 0) ≤
          ((m - i.val : ℕ) : ℝ) / (m : ℝ) := by
        split_ifs
        · ring_nf; exact le_rfl
        · positivity
      have hsum : (i.val : ℝ) / (m : ℝ) + ((m - i.val : ℕ) : ℝ) / (m : ℝ) = 1 := by
        rw [← add_div, Nat.cast_sub hi_le]
        field_simp [hmR.ne']; ring
      linarith
  -- Simplify ∑_{r < k} (1 / m) / (2 √(k - r)) = groverHarmonicSqrtSum k / (2 * m)
  have hH_eq :
      ∑ r ∈ Finset.range k, (1 : ℝ) / (m : ℝ) / (2 * Real.sqrt ((k : ℝ) - r)) =
      groverHarmonicSqrtSum k / (2 * (m : ℝ)) := by
    unfold groverHarmonicSqrtSum
    rw [Finset.sum_div]
    have hbij :
        ∑ r ∈ Finset.range k, (1 : ℝ) / (m : ℝ) / (2 * Real.sqrt ((k : ℝ) - r)) =
        ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (d : ℝ) / (2 * (m : ℝ)) := by
      refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro d hd; rw [Finset.mem_Icc] at hd
        exact ⟨k - d, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hrk : r ≤ k := (Finset.mem_range.mp hr).le
        rw [Nat.cast_sub hrk]
        ring
    exact hbij
  have hHpos : 0 < groverHarmonicSqrtSum k := harm_posG hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hsm_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmR.le
  have hlhs :
      (∑ r ∈ Finset.range k, (1 : ℝ) / (m : ℝ) / (2 * Real.sqrt ((k : ℝ) - r))) /
        ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ)) =
      (2 / Real.pi) / Real.sqrt (m : ℝ) := by
    rw [hH_eq]
    field_simp [hHpos.ne', hpi.ne', hmR.ne', hsm.ne']
    nlinarith [hsm_sq]
  rw [hlhs] at hgen
  exact hgen

/-- **Unconditional strict `(4, 4)` floor directly against Google's `SolvesFindAll`:**
Strictly beats `relCost_floor_allC = 1 / π` by `> +14.54%` using `JointFindAllCore.c44`! -/
theorem relCost_floor_4_4_unconditional (F : FindAllFiller) (hF : SolvesFindAll F)
    (hcell : F.cells 4 4 = true) :
    (11454 / 10000 : ℝ) * (1 / Real.pi) < (F.relCost 4 4 : ℝ) := by
  have hc44 : ∀ r < 4, 0 ≤ JointFindAllCore.c44 r := fun r hr => by
    interval_cases r <;> norm_num [JointFindAllCore.c44]
  have hgen := relCost_floor_general_johnson F hF 4 4 (by omega) (by omega) hcell
    JointFindAllCore.c44 hc44 fun b hb z => by
      have hl2 : ∀ x : Fin (min 4 (4 - b) + 1) → ℝ,
          JointFindAllCore.sqNorm
            (JointFindAllCore.tridiagApply (min 4 (4 - b))
              (fun t => JointFindAllCore.c44 (b + t) * JointFindAllCore.spinWeight 4 t) x) ≤
          1 ^ 2 * JointFindAllCore.sqNorm x := by
        intro x
        interval_cases b
        · simpa using JointFindAllCore.cell_4_4_all_blocks_norm_le_one (s := 4) (a := 0) (b := 0)
            le_rfl (by omega) x
        · simpa using JointFindAllCore.cell_4_4_all_blocks_norm_le_one (s := 4) (a := 0) (b := 1)
            le_rfl (by omega) x
        · simpa using JointFindAllCore.cell_4_4_all_blocks_norm_le_one (s := 4) (a := 0) (b := 2)
            le_rfl (by omega) x
        · simpa using JointFindAllCore.cell_4_4_all_blocks_norm_le_one (s := 4) (a := 0) (b := 3)
            le_rfl (by omega) x
      simpa using tridiagQuad_le_of_l2 (min 4 (4 - b))
        (fun t => JointFindAllCore.c44 (b + t) * JointFindAllCore.spinWeight 4 t) 1 (by norm_num) hl2 z
  have hsep := JointFindAllCore.cell_4_4_strict_beats_allC
  dsimp only at hsep
  have hH4 : groverHarmonicSqrtSum 4 = (1 : ℝ) + 1 / Real.sqrt 2 + 1 / Real.sqrt 3 + 1 / 2 := by
    unfold groverHarmonicSqrtSum
    have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, h4, div_one]
    ring
  have hF44 :
      ∑ r ∈ Finset.range 4, JointFindAllCore.c44 r / (2 * Real.sqrt ((4 : ℝ) - r)) =
      (1 / 2 : ℝ) * (JointFindAllCore.c44 0 / 2 + JointFindAllCore.c44 1 / Real.sqrt 3 +
        JointFindAllCore.c44 2 / Real.sqrt 2 + JointFindAllCore.c44 3) := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero]
    have h3 : (4 : ℝ) - 1 = 3 := by norm_num
    have h2 : (4 : ℝ) - 2 = 2 := by norm_num
    have h1 : (4 : ℝ) - 3 = 1 := by norm_num
    rw [h3, h2, h1, h4, Real.sqrt_one]
    ring
  have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hH4, hsq4] at hgen
  have hF44' :
      ∑ r ∈ Finset.range 4, JointFindAllCore.c44 r / (2 * Real.sqrt (((4 : ℕ) : ℝ) - r)) =
      (1 / 2 : ℝ) * (JointFindAllCore.c44 0 / 2 + JointFindAllCore.c44 1 / Real.sqrt 3 +
        JointFindAllCore.c44 2 / Real.sqrt 2 + JointFindAllCore.c44 3) := by
    simpa only [Nat.cast_ofNat] using hF44
  rw [hF44'] at hgen
  exact hsep.trans_le hgen

/-- **Unconditional dimerization floor for ALL `2 * k ≤ m + 2` directly against `SolvesFindAll`:**
Applies to all 45 open cells with `2 ≤ k ≤ m / 2` (plus `(2, 2)` and boundary cases `2 * k ≤ m + 2`)
for ANY disjoint-edge dimer indicator `ind : ℕ → Bool` (`∀ r, (ind r && ind (r + 1)) = false`). -/
theorem relCost_floor_dimer_unconditional (F : FindAllFiller) (hF : SolvesFindAll F)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : 2 * k ≤ m + 2) (hcell : F.cells m k = true)
    (ind : ℕ → Bool) (hdisj : ∀ r, (ind r && ind (r + 1)) = false) :
    (∑ r ∈ Finset.range k,
      if ind r then 1 / (2 * Real.sqrt (((k : ℝ) - r) * (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))))
      else 0) /
      ((Real.pi / 4) * groverHarmonicSqrtSum k / Real.sqrt (m : ℝ)) ≤
    (F.relCost m k : ℝ) := by
  let c : ℕ → ℝ := fun r =>
    if r < k ∧ ind r = true then 1 / JointFindAllCore.spinWeight m r else 0
  have hc : ∀ r < k, 0 ≤ c r := fun r _ => by
    dsimp only [c]; split_ifs
    · exact div_nonneg zero_le_one (JointFindAllCore.spinWeight_nonneg m r)
    · exact le_rfl
  have hgen := relCost_floor_general_johnson F hF m k hm hk hcell c hc fun b hb z => by
    have hl2 : ∀ x : Fin (min m (k - b) + 1) → ℝ,
        JointFindAllCore.sqNorm
          (JointFindAllCore.tridiagApply (min m (k - b))
            (fun t => c (b + t) * JointFindAllCore.spinWeight m t) x) ≤
        1 ^ 2 * JointFindAllCore.sqNorm x := by
      intro x
      simpa using JointFindAllCore.dimer_tridiag_l2_le_one (min m (k - b))
        (fun t => c (b + t) * JointFindAllCore.spinWeight m t)
        (fun t => by
          dsimp only [c]
          by_cases h1 : b + t < k ∧ ind (b + t) = true
          · have h2 : ind (b + (t + 1)) = false := by
              have hd := hdisj (b + t)
              have heq : b + (t + 1) = b + t + 1 := by omega
              rw [heq]
              rw [h1.2] at hd; simpa using hd
            simp [h1, h2]
          · simp [h1])
        (fun t => by
          dsimp only [c]
          split_ifs with h1
          · have hpos : 0 < JointFindAllCore.spinWeight m (b + t) := by
              unfold JointFindAllCore.spinWeight
              apply Real.sqrt_pos.mpr
              have h1' : (0 : ℝ) < ((b + t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
              have h2' : (0 : ℝ) < ((m - (b + t) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - (b + t))
              exact mul_pos h1' h2'
            have hmono : JointFindAllCore.spinWeight m t ≤ JointFindAllCore.spinWeight m (b + t) := by
              by_cases hb0 : b = 0
              · subst hb0; simp
              · unfold JointFindAllCore.spinWeight
                apply Real.sqrt_le_sqrt
                have hsub : (t + 1) * (m - t) ≤ (b + t + 1) * (m - (b + t)) := by
                  have hbt : b + t < k := h1.1
                  have hm1 : t + (b + t) + 1 ≤ m := by omega
                  have hdiff : (b + t + 1) * (m - (b + t)) =
                      (t + 1) * (m - t) + b * (m - (t + (b + t) + 1)) := by
                    zify [show t ≤ m by omega, show b + t ≤ m by omega, show t + (b + t) + 1 ≤ m by omega]
                    ring
                  omega
                exact_mod_cast hsub
            rw [abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one hpos.le)
              (JointFindAllCore.spinWeight_nonneg m t))]
            rw [one_div_mul_eq_div, div_le_one hpos]
            exact hmono
          · simp) x
    simpa using tridiagQuad_le_of_l2 (min m (k - b))
      (fun t => c (b + t) * JointFindAllCore.spinWeight m t) 1 (by norm_num) hl2 z
  have hobj_eq :
      ∑ r ∈ Finset.range k, c r / (2 * Real.sqrt ((k : ℝ) - r)) =
      ∑ r ∈ Finset.range k,
        if ind r then 1 / (2 * Real.sqrt (((k : ℝ) - r) * (((r + 1 : ℕ) : ℝ) * ((m - r : ℕ) : ℝ))))
        else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    dsimp only [c]
    by_cases hind : ind r = true
    · simp only [hrk, hind, and_self, ↓reduceIte]
      unfold JointFindAllCore.spinWeight
      have hkr : 0 ≤ (k : ℝ) - r := by
        have : (r : ℝ) ≤ k := by exact_mod_cast hrk.le
        linarith
      rw [Real.sqrt_mul hkr]
      ring
    · simp [hrk, hind]
  rw [hobj_eq] at hgen
  exact hgen

end GroverParallel
