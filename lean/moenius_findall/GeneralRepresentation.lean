import NormalizedTwo

/-! A general representation obligation and proved perturbation transfer.
The representation obligation is stated as a proposition, not asserted.
-/

open scoped Matrix
namespace FiniteJohnson.GeneralRepresentation
open GroverParallel PairGram JointFindAllCore

def qform {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j*x i*x j

/-- A two-sided entrywise envelope controls every vector, without symmetry. -/
theorem entrywise_error_bound {ι : Type} [Fintype ι]
    (E : ι → ι → ℝ) (η : ℝ) (hη : 0 ≤ η) (hE : ∀ i j, |E i j| ≤ η)
    (x : ι → ℝ) : |qform E x| ≤ (Fintype.card ι:ℝ)*η*energy x := by
  have hp : ∀ i j, |E i j*x i*x j| ≤ (η/2)*((x i)^2+(x j)^2) := by
    intro i j
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right (hE i j)
      (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    have h₂ : 2 * |x i| * |x j| ≤ (x i)^2+(x j)^2 := by
      nlinarith [sq_nonneg (|x i| - |x j|),sq_abs (x i),sq_abs (x j)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hη
    nlinarith
  have hs : (∑ i : ι, ∑ j : ι, ((x i)^2+(x j)^2)) =
      2*(Fintype.card ι:ℝ)*energy x := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    unfold energy
    ring
  calc
    |qform E x| ≤ ∑ i, |∑ j, E i j*x i*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |E i j*x i*x j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (η/2)*((x i)^2+(x j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ = (η/2)*(∑ i : ι, ∑ j : ι, ((x i)^2+(x j)^2)) := by
      simp only [Finset.mul_sum]
    _ = _ := by rw [hs]; ring

def blockLength (s r a b : ℕ) : ℕ := min (s-2*a) (r+1-(a+b))

/-- An exact orthogonal realization of the actual complete-subset-space
parity operator as limiting path blocks plus finite error matrices.
The linear equivalence and its energy identity include completeness.
-/
structure JohnsonModel (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    (r : ℕ) (c : ℕ → ℝ) (B : Finset α) where
  a : β → ℕ
  b : β → ℕ
  h2a : ∀ j, 2*a j ≤ B.card
  hab : ∀ j, a j+b j ≤ r+1
  coordinates : (lev α (r+1) → ℝ) ≃ₗ[ℝ]
    (∀ j : β, Fin (blockLength B.card r (a j) (b j)+1) → ℝ)
  orthogonal : ∀ x, (∑ j, energy (coordinates x j)) = energy x
  error : ∀ j : β, Matrix (Fin (blockLength B.card r (a j) (b j)+1))
    (Fin (blockLength B.card r (a j) (b j)+1)) ℝ
  realization : ∀ x,
    qform (fun S T => gapPotential α r c S T-
      (-1:ℝ)^((S.1 ∩ B).card)*gapPotential α r c S T*(-1:ℝ)^((T.1 ∩ B).card)) x =
    ∑ j, (tridiagQuad (blockLength B.card r (a j) (b j))
      (fun t => c (a j+b j+t)*spinWeight (B.card-2*a j) t) (coordinates x j)+
      qform (error j) (coordinates x j))

/-- Exact remaining uniform representation/perturbation task. The coefficient
and threshold are uniform over all queried sets and all block multiplicities.
No theorem below claims this proposition for any new cell.
-/
def UniformRepresentationTask (m r : ℕ) (c : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, max N₀ (2*(r+1)) ≤ N →
    ∀ B : Finset (Fin N), B.card ≤ m →
      ∃ M : ℕ, ∃ model : JohnsonModel (Fin N) (Fin M) r c B,
        ∀ j i l, |model.error j i l| ≤ C/(N:ℝ)

def RemainingTask44 : Prop := UniformRepresentationTask 4 3 c44

lemma path_inner (L : ℕ) (hL : L ≤ 4) (y : ℕ → ℝ) (x : Fin (L+1) → ℝ) :
    tridiagQuad L y x = ∑ i, x i*tridiagApply L y x i := by
  interval_cases L <;>
    norm_num [tridiagQuad,tridiagApply,Fin.sum_univ_succ] <;> ring

/-- The existing limiting `(4,4)` certificate also bounds its quadratic form. -/
theorem limiting44_quad {s a b : ℕ} (hs : s ≤ 4) (ha : 2*a ≤ s)
    (x : Fin (blockLength s 3 a b+1) → ℝ) :
    tridiagQuad (blockLength s 3 a b)
      (fun t => c44 (a+b+t)*spinWeight (s-2*a) t) x ≤ energy x := by
  let L := blockLength s 3 a b
  let y := fun t => c44 (a+b+t)*spinWeight (s-2*a) t
  have hL : L ≤ 4 := by dsimp [L,blockLength]; omega
  have hn := cell_4_4_all_blocks_norm_le_one hs ha x
  change energy (tridiagApply L y x) ≤ energy x at hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L+1)))
    x (tridiagApply L y x)
  change (∑ i, x i*tridiagApply L y x i)^2 ≤ energy x*energy (tridiagApply L y x) at hc
  rw [← path_inner L hL y x] at hc
  have hh := mul_le_mul_of_nonneg_left hn (energy_nonneg x)
  change tridiagQuad L y x ≤ energy x
  by_cases hneg : tridiagQuad L y x ≤ 0
  · exact hneg.trans (energy_nonneg x)
  · have hp : 0 < tridiagQuad L y x := lt_of_not_ge hneg
    nlinarith [energy_nonneg x]

/-- Given the exact representation, the actual parity operator has a uniform
quadratic bound. The factor five is the largest block dimension at `(4,4)`.
-/
theorem model44_quad {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (B : Finset α) (hB : B.card ≤ 4) (model : JohnsonModel α β 3 c44 B)
    (η : ℝ) (hη : 0 ≤ η) (hE : ∀ j i l, |model.error j i l| ≤ η)
    (x : lev α 4 → ℝ) :
    qform (fun S T => gapPotential α 3 c44 S T-
      (-1:ℝ)^((S.1 ∩ B).card)*gapPotential α 3 c44 S T*(-1:ℝ)^((T.1 ∩ B).card)) x ≤
      (1+5*η)*energy x := by
  rw [model.realization]
  calc
    _ ≤ ∑ j, (1+5*η)*energy (model.coordinates x j) := by
      apply Finset.sum_le_sum
      intro j _
      have hl := limiting44_quad hB (model.h2a j) (model.coordinates x j)
      have he := entrywise_error_bound (model.error j) η hη (hE j) (model.coordinates x j)
      have hd : (blockLength B.card 3 (model.a j) (model.b j)+1:ℝ) ≤ 5 := by
        have : blockLength B.card 3 (model.a j) (model.b j)+1 ≤ 5 := by
          dsimp [blockLength]; omega
        exact_mod_cast this
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at he
      have hm := mul_le_mul_of_nonneg_right hd
        (mul_nonneg hη (energy_nonneg (model.coordinates x j)))
      nlinarith [le_abs_self (qform (model.error j) (model.coordinates x j))]
    _ = _ := by rw [← Finset.mul_sum,model.orthogonal]

theorem scaled_HY_of_quad_bound {ι : Type} [Fintype ι] {d : ℕ}
    (Y : ι → ι → ℝ) (D : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (h : ∀ x, qform (fun S T => Y S T-D S*Y S T*D T) x ≤ M*energy x) :
    HY (d := d) (fun S T => Y S T/M) D := by
  apply FiniteJohnson.HY_of_real_quadratic
  intro x
  have he : (∑ S, ∑ T, (Y S T/M-D S*(Y S T/M)*D T)*x S*x T) =
      qform (fun S T => Y S T-D S*Y S T*D T) x/M := by
    simp only [qform,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [he,div_le_iff₀ hM]
  simpa [energy,mul_comm] using h x

/-- A proved conditional `(4,4)` full-space HY transfer. Constructing the
JohnsonModel and its C/N envelope is exactly the unproved RemainingTask44.
-/
theorem model44_HY {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (B : Finset α) (hB : B.card ≤ 4) (model : JohnsonModel α β 3 c44 B)
    (η : ℝ) (hη : 0 ≤ η) (hE : ∀ j i l, |model.error j i l| ≤ η) {d : ℕ} :
    HY (d := d) (fun S T => gapPotential α 3 c44 S T/(1+5*η))
      (fun S => (-1:ℝ)^((S.1 ∩ B).card)) := by
  apply scaled_HY_of_quad_bound _ _ _ (by linarith)
  exact model44_quad B hB model η hη hE

/-- The exact remaining task would give one uniform eventual full-space HY
theorem. The representation task remains an explicit hypothesis.
-/
theorem task44_eventual_HY (htask : RemainingTask44) {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, max N₀ 8 ≤ N →
      ∀ B : Finset (Fin N), B.card ≤ 4 →
        HY (d := d) (fun S T => gapPotential (Fin N) 3 c44 S T/(1+5*(C/(N:ℝ))))
          (fun S => (-1:ℝ)^((S.1 ∩ B).card)) := by
  obtain ⟨C,hC,N₀,hmodels⟩ := htask
  refine ⟨C,hC,N₀,?_⟩
  intro N hN B hB
  obtain ⟨M,model,hE⟩ := hmodels N hN B hB
  apply model44_HY B hB model (C/(N:ℝ))
  · exact div_nonneg hC (Nat.cast_nonneg N)
  · exact hE

end FiniteJohnson.GeneralRepresentation
