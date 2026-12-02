/-
Copyright 2026 Marlon Moenius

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
import LowerBounds.Grover.FindAllOracle
import JointResolution
import LowerBounds.Grover.ParallelOracle
import LowerBounds.Grover.ParallelLink
import Mathlib

/-!
# Orthogonal sectors for one synchronous parallel oracle call

This module uses joint slot projections rather than a telescoping Gram bound.
-/

open QuantumComputation.Specs Operator GroverLowerBound
open scoped Matrix

namespace GroverParallel
namespace ParitySlots

/-! ### Helpers on the set-marking oracle -/

private abbrev mkT {n : ℕ} (S : Finset (Fin (2 ^ n))) : Fin (2 ^ n) → Fin (2 ^ 1) :=
  fun x => if x ∈ S then (1 : Fin (2 ^ 1)) else 0

private lemma setMarking_val' {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    (groverSetMarkingOracle S).1 = ((tableAddPerm (mkT S))⁻¹).permMatrix ℂ := rfl

private lemma fin_two_double' : ∀ c : Fin (2 ^ 1), c + c = 0 := by
  decide

private lemma tab_invol' {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ 1)) (l : Fin (2 ^ (n + 1))) :
    tableAddPerm f (tableAddPerm f l) = l := by
  apply (splitBasisEquiv n 1).injective
  rw [GroverLowerBound.split_tableAddPerm, GroverLowerBound.split_tableAddPerm]
  refine Prod.ext rfl ?_
  dsimp only
  rw [add_assoc, fin_two_double', add_zero]

private lemma tab_inv_eq' {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ 1)) :
    (tableAddPerm f)⁻¹ = tableAddPerm f :=
  Equiv.ext fun l => Equiv.Perm.inv_eq_iff_eq.mpr (tab_invol' f l).symm

private lemma setMarking_sa' {n : ℕ} (S : Finset (Fin (2 ^ n))) :
    ((groverSetMarkingOracle S).1).conjTranspose = (groverSetMarkingOracle S).1 := by
  rw [setMarking_val', Matrix.conjTranspose_permMatrix, inv_inv, tab_inv_eq']

private lemma laddr_cflip' {n : ℕ} (y : Fin (2 ^ (n + 1))) : laddr (cflip n y) = laddr y := by
  have hm : tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n y) = y := by
    unfold cflip
    exact Equiv.apply_symm_apply _ _
  have h := laddr_tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n y)
  rw [hm] at h
  exact h.symm

private lemma inv_apply_one' {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ 1)) (l : Fin (2 ^ (n + 1)))
    (h : f (laddr l) = 1) : (tableAddPerm f)⁻¹ l = cflip n l := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have hm : tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n l) = l := by
    unfold cflip
    exact Equiv.apply_symm_apply _ _
  have haddr : laddr (cflip n l) = laddr l := laddr_cflip' l
  have key : tableAddPerm f (cflip n l) =
      tableAddPerm (fun _ : Fin (2 ^ n) => (1 : Fin (2 ^ 1))) (cflip n l) := by
    apply (splitBasisEquiv n 1).injective
    rw [split_tableAddPerm, split_tableAddPerm]
    have h1 : f (splitBasisEquiv n 1 (cflip n l)).1 = 1 := by
      have h2 : (splitBasisEquiv n 1 (cflip n l)).1 = laddr l := haddr
      rw [h2]
      exact h
    exact congrArg (fun y => ((splitBasisEquiv n 1 (cflip n l)).1,
      (splitBasisEquiv n 1 (cflip n l)).2 + y)) h1
  exact (key.trans hm).symm

private lemma inv_apply_zero' {n : ℕ} (f : Fin (2 ^ n) → Fin (2 ^ 1)) (l : Fin (2 ^ (n + 1)))
    (h : f (laddr l) = 0) : (tableAddPerm f)⁻¹ l = l := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (tableAddPerm_eq_self f l h).symm

private lemma slot_apply {n Q : ℕ} (R : QRegister (n + 1) Q) (S : Finset (Fin (2 ^ n)))
    (w : Fin (2 ^ Q) → ℂ) (l : Fin (2 ^ Q)) :
    (R.embedMatrix (groverSetMarkingOracle S).1 *ᵥ w) l =
      if laddr (R.extractIndex l) ∈ S then w (GroverLowerBound.flipEquiv R l) else w l := by
  rw [setMarking_val', GroverLowerBound.perm_apply]
  by_cases h : laddr (R.extractIndex l) ∈ S
  · have hf : mkT S (laddr (R.extractIndex l)) = 1 := if_pos h
    rw [if_pos h, inv_apply_one' _ _ hf, GroverLowerBound.flipEquiv_apply]
  · have hf : mkT S (laddr (R.extractIndex l)) = 0 := if_neg h
    rw [if_neg h, inv_apply_zero' _ _ hf]
    exact congrArg w (QRegister.replaceIndex_extractIndex _ _)

private lemma addr_flip' {n Q : ℕ} (R : QRegister (n + 1) Q) (l : Fin (2 ^ Q)) :
    laddr (R.extractIndex (GroverLowerBound.flipEquiv R l)) = laddr (R.extractIndex l) := by
  rw [GroverLowerBound.flipEquiv_apply, QRegister.extractIndex_replaceIndex]
  exact laddr_cflip' _

private lemma mulVec_single_apply'' {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (j l : d) : (M *ᵥ Pi.single j (1 : ℂ)) l = M l j := by
  rw [Matrix.mulVec_single_one]
  rfl

private lemma matrix_ext_mulVec' {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ w, M *ᵥ w = N *ᵥ w) : M = N := by
  ext l j
  have h1 := congrFun (h (Pi.single j 1)) l
  rw [mulVec_single_apply'', mulVec_single_apply''] at h1
  exact h1

/-! ### The reflection data of one slot -/

/-- The diagonal projector onto the basis states of address `x`. -/
private noncomputable def slotE {n Q : ℕ} (R : QRegister (n + 1) Q) (x : Fin (2 ^ n)) :
    Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  Matrix.diagonal fun l => if laddr (R.extractIndex l) = x then (1 : ℂ) else 0

/-- The all-addresses oracle on the slot. -/
private noncomputable def slotF {n Q : ℕ} (R : QRegister (n + 1) Q) :
    Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  R.embedMatrix (groverSetMarkingOracle (Finset.univ : Finset (Fin (2 ^ n)))).1

private lemma slotE_apply {n Q : ℕ} (R : QRegister (n + 1) Q) (x : Fin (2 ^ n))
    (w : Fin (2 ^ Q) → ℂ) (l : Fin (2 ^ Q)) :
    (slotE R x *ᵥ w) l = if laddr (R.extractIndex l) = x then w l else 0 := by
  unfold slotE
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

private lemma slotF_apply {n Q : ℕ} (R : QRegister (n + 1) Q) (w : Fin (2 ^ Q) → ℂ)
    (l : Fin (2 ^ Q)) : (slotF R *ᵥ w) l = w (GroverLowerBound.flipEquiv R l) := by
  unfold slotF
  rw [slot_apply, if_pos (Finset.mem_univ _)]

private lemma slotE_sa {n Q : ℕ} (R : QRegister (n + 1) Q) (x : Fin (2 ^ n)) :
    (slotE R x)ᴴ = slotE R x := by
  unfold slotE
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext l
  by_cases h : laddr (R.extractIndex l) = x <;> simp [h]

private lemma slotE_id {n Q : ℕ} (R : QRegister (n + 1) Q) (x : Fin (2 ^ n)) :
    slotE R x * slotE R x = slotE R x := by
  unfold slotE
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext l
  split_ifs <;> simp

private lemma slotE_orth {n Q : ℕ} (R : QRegister (n + 1) Q) (x y : Fin (2 ^ n))
    (hxy : x ≠ y) : slotE R x * slotE R y = 0 := by
  unfold slotE
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext l
  by_cases h : laddr (R.extractIndex l) = x
  · have h2 : ¬ laddr (R.extractIndex l) = y := fun h2 => hxy (h.symm.trans h2)
    simp [h, h2, hxy]
  · simp [h]

private lemma slotF_sa {n Q : ℕ} (R : QRegister (n + 1) Q) : (slotF R)ᴴ = slotF R := by
  unfold slotF
  rw [← QRegister.embedMatrix_conjTranspose, setMarking_sa']

private lemma slotF_inv {n Q : ℕ} (R : QRegister (n + 1) Q) : slotF R * slotF R = 1 := by
  have h : (slotF R)ᴴ * slotF R = 1 :=
    Unitary.star_mul_self_of_mem
      (R.embedUnitary (groverSetMarkingOracle (Finset.univ : Finset (Fin (2 ^ n))))).2
  rw [slotF_sa] at h
  exact h

private lemma slotF_comm {n Q : ℕ} (R : QRegister (n + 1) Q) (x : Fin (2 ^ n)) :
    slotF R * slotE R x = slotE R x * slotF R := by
  apply matrix_ext_mulVec'
  intro w
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext l
  simp only [slotF_apply, slotE_apply, addr_flip']

private lemma slot_proj_apply {n Q : ℕ} (R : QRegister (n + 1) Q) (x : Fin (2 ^ n))
    (w : Fin (2 ^ Q) → ℂ) (l : Fin (2 ^ Q)) :
    (reflProj (slotE R) (slotF R) x *ᵥ w) l =
      if laddr (R.extractIndex l) = x then (1 / 2 : ℂ) * (w l - w (GroverLowerBound.flipEquiv R l)) else 0 := by
  have h : reflProj (slotE R) (slotF R) x *ᵥ w =
      (1 / 2 : ℂ) • (slotE R x *ᵥ w - slotE R x *ᵥ (slotF R *ᵥ w)) := by
    unfold reflProj
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  rw [h, Pi.smul_apply, Pi.sub_apply, slotE_apply, slotE_apply, slotF_apply, smul_eq_mul]
  by_cases hx : laddr (R.extractIndex l) = x
  · simp [hx]
  · simp [hx]

private lemma slot_eq_refl {n k Q : ℕ} (R : QRegister (n + 1) Q) (S : KSet n k) :
    R.embedMatrix (groverSetMarkingOracle S.1).1 =
      1 + ∑ x, (((signX x S : ℝ) : ℂ) - 1) • reflProj (slotE R) (slotF R) x := by
  apply matrix_ext_mulVec'
  intro w
  funext l
  have hL : (R.embedMatrix (groverSetMarkingOracle S.1).1 *ᵥ w) l =
      if laddr (R.extractIndex l) ∈ S.1 then w (GroverLowerBound.flipEquiv R l) else w l :=
    slot_apply R S.1 w l
  rw [hL]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slot_proj_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : laddr (R.extractIndex l) ∈ S.1
  · simp only [signX, if_pos h]
    push_cast
    ring
  · simp only [signX, if_neg h]
    push_cast
    ring


private lemma star_ofReal' (c : ℝ) : star ((c : ℝ) : ℂ) = (c : ℂ) :=
  Complex.conj_ofReal c

private lemma star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h]
  exact star_ofReal' _

private lemma reflProj_sa {α : Type} {d : ℕ} (E : α → Matrix (Fin d) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin d) ℂ) (hEsa : ∀ x, (E x)ᴴ = E x) (hFsa : Fᴴ = F)
    (hcomm : ∀ x, F * E x = E x * F) (x : α) : (reflProj E F x)ᴴ = reflProj E F x := by
  unfold reflProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hEsa, hFsa,
    hcomm x, star_half]

private lemma reflProj_id {α : Type} {d : ℕ} (E : α → Matrix (Fin d) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin d) ℂ) (hEid : ∀ x, E x * E x = E x) (hFinv : F * F = 1)
    (hcomm : ∀ x, F * E x = E x * F) (x : α) :
    reflProj E F x * reflProj E F x = reflProj E F x := by
  have e1 : E x * F * E x = E x * F := by
    rw [mul_assoc, hcomm x, ← mul_assoc, hEid]
  have e2 : E x * F * (E x * F) = E x := by
    rw [← mul_assoc, e1, mul_assoc, hFinv, mul_one]
  have e3 : E x * (E x * F) = E x * F := by
    rw [← mul_assoc, hEid]
  have hsq : (E x - E x * F) * (E x - E x * F) = (E x - E x * F) + (E x - E x * F) := by
    simp only [mul_sub, sub_mul, hEid, e1, e2, e3]
    abel
  unfold reflProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, ← two_smul ℂ, smul_smul]
  congr 1
  norm_num

private lemma reflProj_orth {α : Type} {d : ℕ} (E : α → Matrix (Fin d) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin d) ℂ) (hEorth : ∀ x y, x ≠ y → E x * E y = 0)
    (hFinv : F * F = 1) (hcomm : ∀ x, F * E x = E x * F) (x y : α) (hxy : x ≠ y) :
    reflProj E F x * reflProj E F y = 0 := by
  have e : E x * F * E y = E x * E y * F := by
    rw [mul_assoc, hcomm y, ← mul_assoc]
  have e' : E x * F * (E y * F) = E x * E y := by
    rw [← mul_assoc, e, mul_assoc, hFinv, mul_one]
  have e'' : E x * (E y * F) = E x * E y * F := (mul_assoc _ _ _).symm
  have h0 : (E x - E x * F) * (E y - E y * F) = 0 := by
    simp only [mul_sub, sub_mul, e, e', e'', hEorth x y hxy, zero_mul, sub_self]
  unfold reflProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h0, smul_zero]

/-- A family of orthogonal self-adjoint idempotents together with the complement of their sum. -/
private lemma comp_family {α : Type} [Fintype α] {d : ℕ} (Pa : α → Matrix (Fin d) (Fin d) ℂ)
    (hsa : ∀ x, (Pa x)ᴴ = Pa x) (hid : ∀ x, Pa x * Pa x = Pa x)
    (horth : ∀ x y, x ≠ y → Pa x * Pa y = 0) :
    (1 - ∑ x, Pa x)ᴴ = 1 - ∑ x, Pa x ∧
    (1 - ∑ x, Pa x) * (1 - ∑ x, Pa x) = 1 - ∑ x, Pa x ∧
    (∀ x, (1 - ∑ y, Pa y) * Pa x = 0) ∧ (∀ x, Pa x * (1 - ∑ y, Pa y) = 0) := by
  have hl : ∀ x, (∑ y, Pa y) * Pa x = Pa x := by
    intro x
    rw [Finset.sum_mul, Finset.sum_eq_single x]
    · exact hid x
    · intro y _ hy
      exact horth y x hy
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hr : ∀ x, Pa x * (∑ y, Pa y) = Pa x := by
    intro x
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · exact hid x
    · intro y _ hy
      exact horth x y (Ne.symm hy)
    · intro h
      exact absurd (Finset.mem_univ x) h
  have h3 : ∀ x, (1 - ∑ y, Pa y) * Pa x = 0 := by
    intro x
    rw [sub_mul, one_mul, hl, sub_self]
  have h4 : ∀ x, Pa x * (1 - ∑ y, Pa y) = 0 := by
    intro x
    rw [mul_sub, mul_one, hr, sub_self]
  refine ⟨?_, ?_, h3, h4⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    simp only [hsa]
  · calc (1 - ∑ x, Pa x) * (1 - ∑ x, Pa x)
        = (1 - ∑ x, Pa x) - (1 - ∑ x, Pa x) * ∑ x, Pa x := by rw [mul_sub, mul_one]
      _ = 1 - ∑ x, Pa x := by
        rw [Finset.mul_sum, Finset.sum_eq_zero fun y _ => h3 y, sub_zero]

/-! ## Complete local slot resolutions -/

private noncomputable def slotResolution {n Q : ℕ} (R : QRegister (n + 1) Q) :
    Resolution (Option (Fin (2 ^ n))) (2 ^ Q) := by
  let A := reflProj (slotE R) (slotF R)
  have hsa := reflProj_sa (slotE R) (slotF R) (slotE_sa R) (slotF_sa R) (slotF_comm R)
  have hid := reflProj_id (slotE R) (slotF R) (slotE_id R) (slotF_inv R) (slotF_comm R)
  have ho := reflProj_orth (slotE R) (slotF R) (slotE_orth R) (slotF_inv R) (slotF_comm R)
  obtain ⟨h0sa, h0id, h0x, hx0⟩ := comp_family A hsa hid ho
  refine ⟨(fun o => Option.elim o (1 - ∑ x, A x) A), ?_, ?_, ?_, ?_⟩
  · rintro (_ | x)
    · exact h0sa
    · exact hsa x
  · rintro (_ | x)
    · exact h0id
    · exact hid x
  · rintro (_ | p) (_ | q) hpq
    · exact absurd rfl hpq
    · exact h0x q
    · exact hx0 p
    · exact ho p q fun h => hpq (by rw [h])
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    abel

def slotSign {n k : ℕ} : Option (Fin (2 ^ n)) → KSet n k → ℝ
  | none => fun _ => 1
  | some x => signX x

private lemma slot_split {n k Q : ℕ} (R : QRegister (n + 1) Q) (S : KSet n k) :
    R.embedMatrix (groverSetMarkingOracle S.1).1 =
      ∑ p, ((slotSign p S : ℝ) : ℂ) • (slotResolution R).proj p := by
  rw [Fintype.sum_option, slot_eq_refl R S]
  simp only [slotResolution, slotSign, Option.elim_none, Option.elim_some,
    Complex.ofReal_one, one_smul, sub_smul, Finset.sum_sub_distrib]
  abel

private lemma embed_sub {a Q : ℕ} (R : QRegister a Q)
    (A B : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) :
    R.embedMatrix (A - B) = R.embedMatrix A - R.embedMatrix B := by
  have h := R.embedMatrix_add (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

private noncomputable def localE (n : ℕ) (x : Fin (2 ^ n)) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.diagonal fun l => if laddr l = x then (1 : ℂ) else 0

private noncomputable def localP (n : ℕ) (p : Option (Fin (2 ^ n))) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  let A := reflProj (localE n) (groverSetMarkingOracle (Finset.univ : Finset (Fin (2 ^ n)))).1
  Option.elim p (1 - ∑ x, A x) A

private lemma slot_proj_embed {n Q : ℕ} (R : QRegister (n + 1) Q)
    (p : Option (Fin (2 ^ n))) : (slotResolution R).proj p = R.embedMatrix (localP n p) := by
  have hE : ∀ x, slotE R x = R.embedMatrix (localE n x) := by
    intro x
    rw [localE, QRegister.embedMatrix_diagonal]
    rfl
  have hA : ∀ x, reflProj (slotE R) (slotF R) x =
      R.embedMatrix (reflProj (localE n)
        (groverSetMarkingOracle (Finset.univ : Finset (Fin (2 ^ n)))).1 x) := by
    intro x
    simp only [reflProj, QRegister.embedMatrix_smul, embed_sub,
      QRegister.embedMatrix_mul, ← hE, slotF]
  cases p with
  | none =>
    simp only [slotResolution, localP, Option.elim_none, embed_sub,
      QRegister.embedMatrix_one, QRegister.embedMatrix_sum, hA]
  | some x => exact hA x

private lemma slot_resolution_comm {n Q : ℕ} (R T : QRegister (n + 1) Q)
    (hRT : R.DisjointWires T) (p q : Option (Fin (2 ^ n))) :
    Commute ((slotResolution R).proj p) ((slotResolution T).proj q) := by
  rw [slot_proj_embed, slot_proj_embed]
  exact QRegister.embedMatrix_comm_of_disjoint R T hRT _ _

/-! ## Parity sets, with cancellation of repeated addresses -/

/-- The parity sign for an address subset. -/
def sigma {n k : ℕ} (B : Finset (Fin (2 ^ n))) (S : KSet n k) : ℝ :=
  ∏ x ∈ B, signX x S

theorem sigma_eq_parity {n k : ℕ} (B : Finset (Fin (2 ^ n))) (S : KSet n k) :
    sigma B S = (-1 : ℝ) ^ (S.1 ∩ B).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [sigma]
  | @insert x B hx ih =>
    rw [sigma, Finset.prod_insert hx]
    change signX x S * sigma B S = _
    rw [ih]
    by_cases h : x ∈ S.1
    · have hI : S.1 ∩ insert x B = insert x (S.1 ∩ B) := by ext y; simp; aesop
      have hxI : x ∉ S.1 ∩ B := by simp [hx]
      rw [hI, Finset.card_insert_of_notMem hxI, pow_succ]
      simp only [signX, if_pos h]
      ring
    · have hI : S.1 ∩ insert x B = S.1 ∩ B := by ext y; simp; aesop
      rw [hI]
      simp [signX, h]

private def toggle {α : Type} [DecidableEq α] (x : α) (B : Finset α) : Finset α :=
  if x ∈ B then B.erase x else insert x B

private theorem toggle_card {α : Type} [DecidableEq α] (x : α) (B : Finset α) :
    (toggle x B).card ≤ B.card + 1 := by
  unfold toggle
  split_ifs with h
  · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (Nat.le_succ _)
  · rw [Finset.card_insert_of_notMem h]

private theorem sigma_toggle {n k : ℕ} (x : Fin (2 ^ n)) (B : Finset (Fin (2 ^ n)))
    (S : KSet n k) : sigma (toggle x B) S = signX x S * sigma B S := by
  classical
  have hs : signX x S * signX x S = 1 := by unfold signX; split_ifs <;> norm_num
  unfold toggle
  by_cases hx : x ∈ B
  · rw [if_pos hx]
    have hprod : sigma B S = signX x S * sigma (B.erase x) S := by
      unfold sigma
      exact (Finset.mul_prod_erase B (fun a => signX a S) hx).symm
    rw [hprod, ← mul_assoc, hs, one_mul]
  · rw [if_neg hx]
    exact Finset.prod_insert hx

/-- The addresses used an odd number of times in the negative answer sectors. -/
def paritySet {n : ℕ} : {m : ℕ} → Sectors (Option (Fin (2 ^ n))) m → Finset (Fin (2 ^ n))
  | 0, _ => ∅
  | _ + 1, (none, p) => paritySet p
  | _ + 1, (some x, p) => toggle x (paritySet p)

theorem paritySet_card {n m : ℕ} (p : Sectors (Option (Fin (2 ^ n))) m) :
    (paritySet p).card ≤ m := by
  induction m with
  | zero => simp [paritySet]
  | succ m ih =>
    rcases p with ⟨(_ | x), p⟩
    · exact (ih p).trans (Nat.le_succ _)
    · exact (toggle_card x (paritySet p)).trans (Nat.add_le_add_right (ih p) 1)

theorem jointSign_eq_sigma {n m k : ℕ} (p : Sectors (Option (Fin (2 ^ n))) m)
    (S : KSet n k) : jointSign (fun _ => slotSign) p S = sigma (paritySet p) S := by
  induction m with
  | zero => simp [jointSign, paritySet, sigma]
  | succ m ih =>
    rcases p with ⟨(_ | x), p⟩
    · simpa only [jointSign, slotSign, one_mul, paritySet] using ih p
    · simpa only [jointSign, slotSign, paritySet, sigma_toggle] using
        congrArg (fun a => signX x S * a) (ih p)

/-! ## The concrete synchronous marking oracle -/

private abbrev slotReg {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q) (i : Fin m) :
    QRegister (n + 1) Q :=
  r.compose (QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt]))

private lemma slot_disjoint_lt {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q) {i j : Fin m}
    (hij : i < j) : (slotReg r i).DisjointWires (slotReg r j) := by
  have h : (i.val + 1) * (n + 1) ≤ j.val * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hij)
  exact QRegister.slice_disjoint_of_le r (i.val * (n + 1)) (n + 1) (j.val * (n + 1)) (n + 1)
    (by nlinarith [i.isLt]) (by nlinarith [j.isLt]) (by nlinarith [h])

private lemma slot_all_comm {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q)
    (i j : Fin m) (p q : Option (Fin (2 ^ n))) :
    Commute ((slotResolution (slotReg r i)).proj p) ((slotResolution (slotReg r j)).proj q) := by
  rcases lt_trichotomy i j with h | h | h
  · exact slot_resolution_comm _ _ (slot_disjoint_lt r h) p q
  · subst j; exact (slotResolution (slotReg r i)).comm p q
  · exact (slot_resolution_comm _ _ (slot_disjoint_lt r h) q p).symm

private lemma embed_list_prod {a Q : ℕ} (r : QRegister a Q) (l : List (Unitary (2 ^ a))) :
    (r.embedUnitary l.prod).1 = (l.map fun U => r.embedMatrix U.1).prod := by
  induction l with
  | nil =>
    rw [List.prod_nil, QRegister.embedUnitary_one, List.map_nil, List.prod_nil]
    rfl
  | cons U t ih =>
    rw [List.prod_cons, QRegister.embedUnitary_mul, List.map_cons, List.prod_cons, ← ih]
    rfl

private lemma oracle_list {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q)
    (S : Finset (Fin (2 ^ n))) :
    (r.embedUnitary (groverParallelMarkingOracle m S)).1 =
      (List.ofFn fun i : Fin m => (slotReg r i).embedMatrix (groverSetMarkingOracle S).1).prod := by
  unfold groverParallelMarkingOracle
  rw [embed_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  exact (congrArg Subtype.val (QRegister.embedUnitary_compose r
    (QRegister.block (i.val * (n + 1)) (n + 1) (by nlinarith [i.isLt]))
    (groverSetMarkingOracle S))).symm

/-- A resolution for all slots at once, independent of the marked input set. -/
noncomputable def parallelResolution {n m Q : ℕ} (r : QRegister ((n + 1) * m) Q) :
    Resolution (Sectors (Option (Fin (2 ^ n))) m) (2 ^ Q) :=
  jointResolution (fun i => slotResolution (slotReg r i)) (slot_all_comm r)

theorem parallel_split {n m k Q : ℕ} (r : QRegister ((n + 1) * m) Q)
    (S : KSet n k) (c : ℕ) : GK n m k Q S c r =
      ∑ p, ((sigma (paritySet p) S : ℝ) : ℂ) • (parallelResolution r).proj p := by
  change (r.embedUnitary (groverParallelMarkingOracle m S.1)).1 = _
  rw [oracle_list, joint_split (fun i => slotResolution (slotReg r i))
    (fun _ => slotSign) (fun i S => (slotReg r i).embedMatrix (groverSetMarkingOracle S.1).1)
    (fun i => slot_split (slotReg r i)) S]
  simp only [jointSign_eq_sigma, parallelResolution, jointResolution]

/-- One synchronous call has unit Gram-drop constant under the parity hypotheses.
There is no telescoping over slots and the potential is not divided by `m`. -/
theorem hH_parallel_parity {n m k Q : ℕ} (Y : KSet n k → KSet n k → ℝ)
    (hY : ∀ B : Finset (Fin (2 ^ n)), B.card ≤ m → HY (d := 2 ^ Q) Y (sigma B))
    (c : ℕ) (r : QRegister ((n + 1) * m) Q) (v : KSet n k → Fin (2 ^ Q) → ℂ) :
    gramY Y v - gramY Y (fun S => GK n m k Q S c r *ᵥ v S) ≤ ∑ S, nsq (v S) :=
  hH_of_split Y (fun S => GK n m k Q S c r) (parallelResolution r).proj
    (fun p => sigma (paritySet p)) (parallelResolution r).sa (parallelResolution r).idem
    (parallelResolution r).orth (parallelResolution r).complete
    (fun S => parallel_split r S c) (fun p => hY _ (paritySet_card p)) v

end ParitySlots
end GroverParallel

#print axioms GroverParallel.ParitySlots.sigma_eq_parity
#print axioms GroverParallel.ParitySlots.paritySet_card
#print axioms GroverParallel.ParitySlots.jointSign_eq_sigma
#print axioms GroverParallel.ParitySlots.parallel_split
#print axioms GroverParallel.ParitySlots.hH_parallel_parity


