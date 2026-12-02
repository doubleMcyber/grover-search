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
import Mathlib

open scoped Matrix

namespace GroverParallel.ParitySlots

/-- A finite orthogonal resolution of the identity. Zero projectors are allowed. -/
structure Resolution (κ : Type) [Fintype κ] (d : ℕ) where
  proj : κ → Matrix (Fin d) (Fin d) ℂ
  sa : ∀ p, (proj p)ᴴ = proj p
  idem : ∀ p, proj p * proj p = proj p
  orth : ∀ p q, p ≠ q → proj p * proj q = 0
  complete : ∑ p, proj p = 1

theorem Resolution.comm {κ : Type} [Fintype κ] {d : ℕ}
    (A : Resolution κ d) (p q : κ) : Commute (A.proj p) (A.proj q) := by
  classical
  by_cases h : p = q
  · subst q; exact Commute.refl _
  · change A.proj p * A.proj q = A.proj q * A.proj p
    rw [A.orth p q h, A.orth q p (Ne.symm h)]

/-! ## Joint products of commuting resolutions -/

/-- Nested tuples avoid identifying function spaces during induction. -/
def Sectors (κ : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => κ × Sectors κ m

instance sectorsZeroUnique (κ : Type) : Unique (Sectors κ 0) :=
  inferInstanceAs (Unique Unit)

instance sectorsFintype {κ : Type} [Fintype κ] (m : ℕ) : Fintype (Sectors κ m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih =>
    letI := ih
    exact inferInstanceAs (Fintype (κ × Sectors κ m))

noncomputable def jointProj {κ : Type} [Fintype κ] {d : ℕ} :
    {m : ℕ} → (Fin m → Resolution κ d) → Sectors κ m → Matrix (Fin d) (Fin d) ℂ
  | 0, _, _ => 1
  | _ + 1, A, p => (A 0).proj p.1 * jointProj (fun i => A i.succ) p.2

private theorem jointProj_comm {κ : Type} [Fintype κ] {d m : ℕ}
    (A : Fin m → Resolution κ d) (M : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i p, Commute M ((A i).proj p)) (p : Sectors κ m) :
    Commute M (jointProj A p) := by
  induction m with
  | zero => exact Commute.one_right M
  | succ m ih =>
    exact (h 0 p.1).mul_right (ih (fun i => A i.succ) (fun i => h i.succ) p.2)

private theorem jointProj_sa {κ : Type} [Fintype κ] {d m : ℕ}
    (A : Fin m → Resolution κ d)
    (hc : ∀ i j p q, Commute ((A i).proj p) ((A j).proj q))
    (p : Sectors κ m) : (jointProj A p)ᴴ = jointProj A p := by
  induction m with
  | zero => exact Matrix.conjTranspose_one
  | succ m ih =>
    change ((A 0).proj p.1 * jointProj (fun i => A i.succ) p.2)ᴴ = _
    rw [Matrix.conjTranspose_mul, ih (fun i => A i.succ) (fun i j => hc i.succ j.succ),
      (A 0).sa]
    exact (jointProj_comm _ _ (fun i q => hc 0 i.succ p.1 q) p.2).eq.symm

private theorem jointProj_mul {κ : Type} [Fintype κ] {d m : ℕ}
    (A : Fin m → Resolution κ d)
    (hc : ∀ i j p q, Commute ((A i).proj p) ((A j).proj q))
    (p q : Sectors κ m) :
    jointProj A p * jointProj A q =
      @ite (Matrix (Fin d) (Fin d) ℂ) (p = q) (Classical.propDecidable _) (jointProj A p) 0 := by
  classical
  induction m with
  | zero =>
    rw [if_pos (Subsingleton.elim p q)]
    simp only [jointProj, one_mul]
  | succ m ih =>
    let T := fun i : Fin m => A i.succ
    have ht := ih T (fun i j => hc i.succ j.succ) p.2 q.2
    have hcomm := jointProj_comm T ((A 0).proj q.1)
      (fun i a => hc 0 i.succ q.1 a) p.2
    change ((A 0).proj p.1 * jointProj T p.2) *
      ((A 0).proj q.1 * jointProj T q.2) = _
    have hrearr : ((A 0).proj p.1 * jointProj T p.2) *
        ((A 0).proj q.1 * jointProj T q.2) =
        ((A 0).proj p.1 * (A 0).proj q.1) * (jointProj T p.2 * jointProj T q.2) := by
      calc ((A 0).proj p.1 * jointProj T p.2) *
            ((A 0).proj q.1 * jointProj T q.2)
          = (A 0).proj p.1 * (jointProj T p.2 * (A 0).proj q.1) * jointProj T q.2 := by
              simp only [mul_assoc]
        _ = (A 0).proj p.1 * ((A 0).proj q.1 * jointProj T p.2) * jointProj T q.2 := by
              rw [← hcomm.eq]
        _ = _ := by simp only [mul_assoc]
    rw [hrearr, ht]
    by_cases h0 : p.1 = q.1
    · rw [← h0, (A 0).idem]
      by_cases h1 : p.2 = q.2
      · have hpq : p = q := Prod.ext h0 h1
        simp [hpq, jointProj, T]
      · have hpq : p ≠ q := fun h => h1 (congrArg Prod.snd h)
        simp [h1, hpq]
    · have hpq : p ≠ q := fun h => h0 (congrArg Prod.fst h)
      rw [(A 0).orth _ _ h0]
      simp [hpq]

private theorem jointProj_sum {κ : Type} [Fintype κ] {d m : ℕ}
    (A : Fin m → Resolution κ d) : ∑ p, jointProj A p = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ m ih =>
    change ∑ p : κ × Sectors κ m,
      (A 0).proj p.1 * jointProj (fun i => A i.succ) p.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact (A 0).complete

noncomputable def jointResolution {κ : Type} [Fintype κ] {d m : ℕ}
    (A : Fin m → Resolution κ d)
    (hc : ∀ i j p q, Commute ((A i).proj p) ((A j).proj q)) :
    Resolution (Sectors κ m) d where
  proj := jointProj A
  sa := jointProj_sa A hc
  idem p := by simpa using jointProj_mul A hc p p
  orth p q h := by simpa [h] using jointProj_mul A hc p q
  complete := jointProj_sum A

def jointSign {κ ι : Type} : {m : ℕ} → (Fin m → κ → ι → ℝ) → Sectors κ m → ι → ℝ
  | 0, _, _, _ => 1
  | _ + 1, ε, p, S => ε 0 p.1 S * jointSign (fun i => ε i.succ) p.2 S

theorem joint_split {κ ι : Type} [Fintype κ] {d m : ℕ}
    (A : Fin m → Resolution κ d) (ε : Fin m → κ → ι → ℝ)
    (G : Fin m → ι → Matrix (Fin d) (Fin d) ℂ)
    (hG : ∀ i S, G i S = ∑ p, ((ε i p S : ℝ) : ℂ) • (A i).proj p)
    (S : ι) : (List.ofFn (fun i => G i S)).prod =
      ∑ p, ((jointSign ε p S : ℝ) : ℂ) • jointProj A p := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero, List.prod_nil, jointSign, jointProj,
      Complex.ofReal_one, one_smul]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, hG 0 S,
      ih (fun i => A i.succ) (fun i => ε i.succ) (fun i => G i.succ) (fun i => hG i.succ)]
    change _ = ∑ p : κ × Sectors κ m,
      ((ε 0 p.1 S * jointSign (fun i => ε i.succ) p.2 S : ℝ) : ℂ) •
        ((A 0).proj p.1 * jointProj (fun i => A i.succ) p.2)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]


end GroverParallel.ParitySlots

#print axioms GroverParallel.ParitySlots.jointResolution
#print axioms GroverParallel.ParitySlots.joint_split
