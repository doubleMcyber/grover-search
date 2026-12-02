import BlockRegularity

/-! Identifying the regularized finite blocks with the limiting paths. -/

open Filter Topology
open scoped Matrix
namespace FiniteJohnson.FourBlocks
open GroverParallel JointFindAllCore GeneralRepresentation

noncomputable def limitingPath (s a b : ℕ) (c : ℕ → ℝ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  fun i j => if i.val+1=j.val ∨ j.val+1=i.val then
    c (a+b+min i.val j.val)*spinWeight (s-2*a) (min i.val j.val) else 0

lemma edgeEntry_zero {s a b t : ℕ} (ha : 2*a ≤ s) (ht : t < blockLength s 3 a b) :
    edgeEntry s a b t 0 = spinWeight (s-2*a) t*Real.sqrt (4-((a+b+t:ℕ):ℝ)) := by
  have hts : t < s-2*a := lt_of_lt_of_le ht (min_le_left _ _)
  have hcast : ((s-2*a-t:ℕ):ℝ)=(s:ℝ)-2*a-t := by
    rw [Nat.cast_sub (by omega : t ≤ s-2*a),Nat.cast_sub ha]
    push_cast
    ring
  have hnonneg : (0:ℝ) ≤ ((t:ℝ)+1)*((s:ℝ)-2*a-t) := by
    rw [← hcast]
    positivity
  unfold edgeEntry spinWeight
  simp only [mul_zero,sub_zero,mul_one,Nat.cast_add,Nat.cast_one,hcast]
  rw [← Real.sqrt_mul hnonneg]
  congr 1
  push_cast
  ring

lemma interpolated_zero_offdiag {s a b : ℕ} (hab : a+b ≤ 4) (c : ℕ → ℝ)
    (i j : Fin (blockLength s 3 a b+1)) (hi : i.val % 2 = 1) (hj : j.val % 2 = 0)
    (hadj : i.val+1=j.val ∨ j.val+1=i.val) :
    interpolated (regularized s a b) c 0 i j =
      edgeEntry s a b (min i.val j.val) 0*
        ((tail c (a+b+i.val) 0-tail c (a+b+j.val) 0)/
          (node (a+b+i.val) 0-node (a+b+j.val) 0)) := by
  have hne : i ≠ j := by intro h; subst j; omega
  rw [interpolated_zero_formula hab]
  simp [Matrix.add_apply,Matrix.diagonal_apply_ne _ hne,TriangularCalculus.mask,
    bipartitePart,hi,hj,hadj]

lemma parityBlock_symmetric (s a b : ℕ) (c : ℕ → ℝ) (x : ℝ)
    (i j : Fin (blockLength s 3 a b+1)) : parityBlock s a b c x i j=parityBlock s a b c x j i := by
  unfold parityBlock
  by_cases hsum : (i.val+j.val) % 2 = 1
  · have hsum' : (j.val+i.val) % 2 = 1 := by omega
    by_cases hi : i.val % 2 = 1
    · have hj : j.val % 2 ≠ 1 := by omega
      simp [hsum,hsum',hi,hj]
    · have hj : j.val % 2 = 1 := by omega
      simp [hsum,hsum',hi,hj]
  · have hsum' : (j.val+i.val) % 2 ≠ 1 := by omega
    simp [hsum,hsum']

lemma parityBlock_edge {s a b : ℕ} (ha : 2*a ≤ s) (hab : a+b ≤ 4) (c : ℕ → ℝ)
    (t : ℕ) (ht : t < blockLength s 3 a b) :
    parityBlock s a b c 0 ⟨t,by omega⟩ ⟨t+1,by omega⟩ =
      c (a+b+t)*spinWeight (s-2*a) t := by
  have hsum : (t+(t+1)) % 2 = 1 := by omega
  have hlimit : a+b+t < 4 := by
    have hm := min_le_right (s-2*a) (4-(a+b))
    change t < min (s-2*a) (4-(a+b)) at ht
    omega
  have htail := tail_sub_succ c (a+b+t) hlimit
  have hroot : Real.sqrt (4-((a+b+t:ℕ):ℝ)) ≠ 0 := by
    apply (Real.sqrt_pos.mpr _).ne'
    have hh : ((a+b+t:ℕ):ℝ) < 4 := by exact_mod_cast hlimit
    linarith
  have hidx : a+b+(t+1)=a+b+t+1 := by omega
  have hnode : node (a+b+t) 0-node (a+b+(t+1)) 0=1 := by
    simp only [node,mul_zero,add_zero]
    push_cast
    ring
  by_cases hi : t % 2 = 1
  · have hj : (t+1) % 2 = 0 := by omega
    simp only [parityBlock,Fin.val_mk,hsum,hi,ite_true,ite_false]
    rw [interpolated_zero_offdiag hab c _ _ hi hj (Or.inl rfl)]
    simp only [Fin.val_mk,min_eq_left (by omega : t ≤ t+1)]
    rw [hnode,hidx,htail,edgeEntry_zero ha ht]
    field_simp [hroot] <;> ring
  · have hj : (t+1) % 2 = 1 := by omega
    have hi0 : t % 2 = 0 := by omega
    simp only [parityBlock,Fin.val_mk,hsum,hi,ite_true,ite_false]
    rw [interpolated_zero_offdiag hab c ⟨t+1,by omega⟩ ⟨t,by omega⟩ hj hi0 (Or.inr rfl)]
    simp only [Fin.val_mk,min_eq_right (by omega : t ≤ t+1)]
    have hrev : node (a+b+(t+1)) 0-node (a+b+t) 0 = -1 := by linarith
    rw [hrev,hidx,edgeEntry_zero ha ht]
    have htail' : tail c (a+b+t+1) 0-tail c (a+b+t) 0 =
        -(c (a+b+t)/(2*Real.sqrt (4-((a+b+t:ℕ):ℝ)))) := by
      linarith [htail]
    rw [htail']
    field_simp [hroot] <;> ring

lemma parityBlock_zero_nonadjacent {s a b : ℕ} (hab : a+b ≤ 4) (c : ℕ → ℝ)
    (i j : Fin (blockLength s 3 a b+1))
    (hadj : ¬(i.val+1=j.val ∨ j.val+1=i.val)) : parityBlock s a b c 0 i j=0 := by
  have hbad : ¬(j.val+1=i.val ∨ i.val+1=j.val) := by omega
  unfold parityBlock
  split_ifs with hsum hi
  · have hne : i ≠ j := by intro h; subst j; omega
    rw [interpolated_zero_formula hab]
    simp [Matrix.add_apply,Matrix.diagonal_apply_ne _ hne,TriangularCalculus.mask,bipartitePart,hadj]
  · have hne : j ≠ i := by intro h; subst j; omega
    rw [interpolated_zero_formula hab]
    simp [Matrix.add_apply,Matrix.diagonal_apply_ne _ hne,TriangularCalculus.mask,bipartitePart,hbad]
  · rfl

theorem parityBlock_at_zero {s a b : ℕ} (ha : 2*a ≤ s) (hab : a+b ≤ 4) (c : ℕ → ℝ) :
    parityBlock s a b c 0=limitingPath s a b c := by
  ext i j
  by_cases hij : i.val+1=j.val
  · have ht : i.val < blockLength s 3 a b := by have := j.isLt; omega
    have hj : j=⟨i.val+1,by omega⟩ := by apply Fin.ext; exact hij.symm
    rw [hj]
    have he := parityBlock_edge ha hab c i.val ht
    simpa [limitingPath,min_eq_left (by omega : i.val ≤ i.val+1)] using he
  · by_cases hji : j.val+1=i.val
    · rw [parityBlock_symmetric]
      have ht : j.val < blockLength s 3 a b := by have := i.isLt; omega
      have hi : i=⟨j.val+1,by omega⟩ := by apply Fin.ext; exact hji.symm
      rw [hi]
      have he := parityBlock_edge ha hab c j.val ht
      simpa [limitingPath,min_eq_right (by omega : j.val ≤ j.val+1)] using he
    · rw [parityBlock_zero_nonadjacent hab c i j (by omega)]
      simp [limitingPath,hij,hji]

/-- The error is about the exact limiting path, not an unspecified limit. -/
theorem canonical_path_envelope {s a b : ℕ} (ha : 2*a ≤ s) (hab : a+b ≤ 4) (c : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i j, |parityBlock s a b c (1/(N:ℝ)) i j-limitingPath s a b c i j| ≤ C/(N:ℝ) := by
  simpa only [parityBlock_at_zero ha hab c] using canonical_block_envelope (b := b) ha c

abbrev Parameters := {p : Fin 5 × Fin 3 × Fin 5 //
  2*p.2.1.val ≤ p.1.val ∧ p.2.1.val+p.2.2.val ≤ 4}

def parameterLength (p : Parameters) : ℕ := blockLength p.1.1.val 3 p.1.2.1.val p.1.2.2.val

/-- One envelope works for every allowed block, irrespective of multiplicity. -/
theorem uniform_canonical_path_envelope (c : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ s a b : ℕ, s ≤ 4 → 2*a ≤ s → a+b ≤ 4 →
        ∀ i j, |parityBlock s a b c (1/(N:ℝ)) i j-limitingPath s a b c i j| ≤ C/(N:ℝ) := by
  classical
  let ι := Σ p : Parameters, (Fin (parameterLength p+1) × Fin (parameterLength p+1))
  let f : ι → ℝ → ℝ := fun z x =>
    parityBlock z.1.1.1.val z.1.1.2.1.val z.1.1.2.2.val c x z.2.1 z.2.2-
      limitingPath z.1.1.1.val z.1.1.2.1.val z.1.1.2.2.val c z.2.1 z.2.2
  have hf : ∀ z, DifferentiableAt ℝ (f z) 0 := by
    intro z
    exact (parityBlock_differentiable z.1.2.1 c z.2.1 z.2.2).sub_const _
  have hz : ∀ z, f z 0=0 := by
    intro z
    dsimp [f]
    rw [parityBlock_at_zero z.1.2.1 z.1.2.2]
    ring
  obtain ⟨C,hC,N₀,hN₀⟩ := uniform_reciprocal_envelope f hf hz
  refine ⟨C,hC,N₀,?_⟩
  intro N hN s a b hs ha hab i j
  have ha' : a < 3 := by omega
  have hb' : b < 5 := by omega
  let p : Parameters := ⟨(⟨s,by omega⟩,⟨a,ha'⟩,⟨b,hb'⟩),ha,hab⟩
  exact hN₀ N hN ⟨p,(i,j)⟩

lemma path_matrix_qform (L : ℕ) (hL : L ≤ 4) (y : ℕ → ℝ) (x : Fin (L+1) → ℝ) :
    qform (fun i j : Fin (L+1) => if i.val+1=j.val ∨ j.val+1=i.val then y (min i.val j.val) else 0) x =
      tridiagQuad L y x := by
  interval_cases L <;>
    norm_num [qform,tridiagQuad,Fin.sum_univ_succ] <;> ring

lemma limitingPath_qform {s a b : ℕ} (hs : s ≤ 4) (c : ℕ → ℝ)
    (x : Fin (blockLength s 3 a b+1) → ℝ) :
    qform (limitingPath s a b c) x =
      tridiagQuad (blockLength s 3 a b) (fun t => c (a+b+t)*spinWeight (s-2*a) t) x := by
  have hL : blockLength s 3 a b ≤ 4 := by dsimp [blockLength]; omega
  unfold limitingPath
  exact path_matrix_qform (blockLength s 3 a b) hL (fun t => c (a+b+t)*spinWeight (s-2*a) t) x

/-- An exact finite decomposition, with no asymptotic error premise. Constructing
this on the complete subset space remains separate from block regularity. -/
structure CanonicalDecomposition (N M : ℕ) (B : Finset (Fin N)) where
  a : Fin M → ℕ
  b : Fin M → ℕ
  h2a : ∀ j, 2*a j ≤ B.card
  hab : ∀ j, a j+b j ≤ 4
  coordinates : (lev (Fin N) 4 → ℝ) ≃ₗ[ℝ]
    (∀ j : Fin M, Fin (blockLength B.card 3 (a j) (b j)+1) → ℝ)
  orthogonal : ∀ x, (∑ j, PairGram.energy (coordinates x j))=PairGram.energy x
  realization : ∀ x,
    qform (fun S T => gapPotential (Fin N) 3 c44 S T-
      (-1:ℝ)^((S.1 ∩ B).card)*gapPotential (Fin N) 3 c44 S T*(-1:ℝ)^((T.1 ∩ B).card)) x =
      ∑ j, qform (parityBlock B.card (a j) (b j) c44 (1/(N:ℝ))) (coordinates x j)

def CanonicalRepresentation44 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, max N₀ 12 ≤ N →
    ∀ B : Finset (Fin N), B.card ≤ 4 → ∃ M : ℕ, Nonempty (CanonicalDecomposition N M B)

lemma qform_sub {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    qform (A-B) x=qform A x-qform B x := by
  simp only [qform,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

/-- Canonical finite decomposition is sufficient: uniform C/N errors are proved
here from the finite formulas rather than added as another assumption. -/
theorem canonical_representation_implies_remaining (h : CanonicalRepresentation44) : RemainingTask44 := by
  obtain ⟨C,hC,N₁,herror⟩ := uniform_canonical_path_envelope c44
  obtain ⟨N₀,hmodels⟩ := h
  refine ⟨C,hC,max (max N₀ N₁) 12,?_⟩
  intro N hN B hB
  have hN₀ : max N₀ 12 ≤ N := by omega
  have hN₁ : N₁ ≤ N := by omega
  obtain ⟨M,⟨model⟩⟩ := hmodels N hN₀ B hB
  let result : JohnsonModel (Fin N) (Fin M) 3 c44 B := {
    a := model.a
    b := model.b
    h2a := model.h2a
    hab := model.hab
    coordinates := model.coordinates
    orthogonal := model.orthogonal
    error := fun j => parityBlock B.card (model.a j) (model.b j) c44 (1/(N:ℝ))-
      limitingPath B.card (model.a j) (model.b j) c44
    realization := by
      intro x
      rw [model.realization]
      apply Finset.sum_congr rfl
      intro j _
      rw [qform_sub,limitingPath_qform hB]
      ring }
  refine ⟨M,result,?_⟩
  intro j i l
  exact herror N hN₁ B.card (model.a j) (model.b j) hB (model.h2a j) (model.hab j) i l

end FiniteJohnson.FourBlocks
