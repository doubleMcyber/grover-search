import PolynomialScaling
import PathIdentification

/-! Exact canonical parity matrices, including the odd-distance-three entries. -/

open scoped Matrix Polynomial
namespace FiniteJohnson.FourBlocks
open GroverParallel GeneralRepresentation Polynomial

noncomputable def normalizedJacobi (N s a b : ℕ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  fun i j => if i=j then diagonalEntry s a b i.val (1/(N:ℝ))
    else if i.val+1=j.val ∨ j.val+1=i.val then
      edgeEntry s a b (min i.val j.val) (1/(N:ℝ))/Real.sqrt (N:ℝ) else 0

noncomputable def parityScale (N : ℕ) {n : ℕ} (i : Fin n) : ℝ :=
  if i.val % 2 = 0 then 1 else 1/Real.sqrt (N:ℝ)

noncomputable def finiteJacobi (N s a b : ℕ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  (N:ℝ) • normalizedJacobi N s a b

noncomputable def finitePotential (N s a b : ℕ) (c : ℕ → ℝ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  aeval (finiteJacobi N s a b) (gapPoly N 3 c)

theorem finiteJacobi_diagonal (N s a b : ℕ) (hN : 0 < N)
    (i : Fin (blockLength s 3 a b+1)) :
    let p : ℝ := a+i.val
    finiteJacobi N s a b i i=p*(s-p)+(4-p)*((N:ℝ)-s-4+p)-
      a*(s-a+1)-b*((N:ℝ)-s-b+1) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [finiteJacobi,Matrix.smul_apply,smul_eq_mul,normalizedJacobi,ite_true,diagonalEntry]
  field_simp [hn] <;> ring

theorem finiteJacobi_upper (N s a b : ℕ) (hN : 0 < N) (t : ℕ)
    (ht : t < blockLength s 3 a b) :
    finiteJacobi N s a b ⟨t,by omega⟩ ⟨t+1,by omega⟩=
      Real.sqrt (((t:ℝ)+1)*((s:ℝ)-2*a-t)*(4-a-b-t)*((N:ℝ)-s-b-3+a+t)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hroot : Real.sqrt (N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hnr : (N:ℝ)/Real.sqrt (N:ℝ)=Real.sqrt (N:ℝ) := by
    rw [div_eq_iff hroot]
    nlinarith [hsq]
  have hne : (⟨t,by omega⟩ : Fin (blockLength s 3 a b+1)) ≠ ⟨t+1,by omega⟩ := by
    intro h
    have hh := congrArg Fin.val h
    change t=t+1 at hh
    omega
  simp only [finiteJacobi,Matrix.smul_apply,smul_eq_mul,normalizedJacobi,hne,
    Fin.val_mk,ite_false,true_or,ite_true,min_eq_left (by omega : t ≤ t+1)]
  rw [show (N:ℝ)*(edgeEntry s a b t (1/(N:ℝ))/Real.sqrt (N:ℝ))=
      ((N:ℝ)/Real.sqrt (N:ℝ))*edgeEntry s a b t (1/(N:ℝ)) by ring,hnr]
  unfold edgeEntry
  rw [← Real.sqrt_mul (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  congr 1
  field_simp [hn] <;> ring

lemma jacobi_intertwine (N s a b : ℕ) (hN : 0 < N) :
    normalizedJacobi N s a b*Matrix.diagonal (parityScale N)=
      Matrix.diagonal (parityScale N)*regularized s a b (1/(N:ℝ)) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hroot : Real.sqrt (N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  ext i j
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hij : i=j
  · subst j
    simp [normalizedJacobi,regularized]
    ring
  · by_cases hadj : i.val+1=j.val ∨ j.val+1=i.val
    · by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 ≠ 0 := by omega
        simp only [normalizedJacobi,regularized,parityScale,hij,hadj,hi,hj,ite_true,ite_false]
        simp only [one_mul]
        rw [div_mul_div_comm,mul_one,← pow_two,hsq]
        ring
      · have hj : j.val % 2 = 0 := by omega
        simp only [normalizedJacobi,regularized,parityScale,hij,hadj,hi,hj,ite_true,ite_false]
        ring
    · simp [normalizedJacobi,regularized,hij,hadj]

theorem aeval_intertwine {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B S : Matrix ι ι ℝ) (h : A*S=S*B) (q : ℝ[X]) : aeval A q*S=S*aeval B q := by
  have hpow : ∀ n : ℕ, A^n*S=S*B^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,ih,← mul_assoc,h,mul_assoc,← pow_succ']
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,add_mul,mul_add,hp,hq]
  | monomial n c =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      Matrix.smul_mul,Matrix.mul_smul,hpow]

lemma normalizedJacobi_symmetric (N s a b : ℕ) : (normalizedJacobi N s a b).IsSymm := by
  change (normalizedJacobi N s a b)ᵀ=normalizedJacobi N s a b
  ext i j
  by_cases hij : i=j
  · subst j
    rfl
  · simp [Matrix.transpose_apply,normalizedJacobi,hij,Ne.symm hij,or_comm,min_comm]

lemma aeval_symmetric {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (q : ℝ[X]) : (aeval A q).IsSymm := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n c =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (hA.pow n).smul c

lemma finitePotential_symmetric (N s a b : ℕ) (c : ℕ → ℝ) : (finitePotential N s a b c).IsSymm :=
  aeval_symmetric _ ((normalizedJacobi_symmetric N s a b).smul (N:ℝ)) _

theorem finitePotential_rescale (N s a b : ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N) :
    finitePotential N s a b c=Real.sqrt (N:ℝ) •
      aeval (normalizedJacobi N s a b) (normalizedPoly N c) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hroot : Real.sqrt (N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))).ne'
  have h := eval_normalizedPoly N c hN (finiteJacobi N s a b)
  simp only [finiteJacobi,smul_smul,one_div_mul_cancel hn,one_smul] at h
  change _=(1/Real.sqrt (N:ℝ)) • finitePotential N s a b c at h
  rw [h]
  simp [smul_smul,hroot]

/-- Every odd-to-even entry is the exact regularized interpolation entry.
This includes the distance-three entries, which need not vanish at finite N. -/
theorem finitePotential_odd_even (N s a b : ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N)
    (i j : Fin (blockLength s 3 a b+1)) (hi : i.val % 2 = 1) (hj : j.val % 2 = 0) :
    finitePotential N s a b c i j=interpolated (regularized s a b) c (1/(N:ℝ)) i j := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hroot : Real.sqrt (N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))).ne'
  have h := aeval_intertwine (normalizedJacobi N s a b) (regularized s a b (1/(N:ℝ)))
    (Matrix.diagonal (parityScale N)) (jacobi_intertwine N s a b (by omega)) (normalizedPoly N c)
  have he := congrArg (fun M => M i j) h
  have hi0 : i.val % 2 ≠ 0 := by omega
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,parityScale,hi0,hj,ite_true,ite_false,mul_one] at he
  rw [interpolated_eq_aeval]
  change _=aeval (regularized s a b (1/(N:ℝ))) (normalizedPoly N c) i j
  rw [finitePotential_rescale N s a b c hN]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [he]
  field_simp [hroot]

/-- The finite physical spectral polynomial has exactly the canonical parity
matrix. No tridiagonal truncation is made in this equality. -/
theorem canonical_parity_exact (N s a b : ℕ) (c : ℕ → ℝ) (hN : 8 ≤ N)
    (i j : Fin (blockLength s 3 a b+1)) :
    (if (i.val+j.val) % 2 = 1 then 2*finitePotential N s a b c i j else 0)=
      parityBlock s a b c (1/(N:ℝ)) i j := by
  unfold parityBlock
  by_cases hsum : (i.val+j.val) % 2 = 1
  · by_cases hi : i.val % 2 = 1
    · have hj : j.val % 2 = 0 := by omega
      simp only [hsum,hi,ite_true]
      rw [finitePotential_odd_even N s a b c hN i j hi hj]
    · have hj : j.val % 2 = 1 := by omega
      have hi0 : i.val % 2 = 0 := by omega
      simp only [hsum,hi,ite_true,ite_false]
      have hs := finitePotential_symmetric N s a b c
      have he : finitePotential N s a b c j i=finitePotential N s a b c i j :=
        congrArg (fun M => M i j) hs.eq
      rw [← he,finitePotential_odd_even N s a b c hN j i hj hi0]
  · simp [hsum]

/-- A uniform C/N envelope for the exact finite spectral parity matrices. -/
theorem uniform_finite_jacobi_envelope (c : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, max N₀ 8 ≤ N →
      ∀ s a b : ℕ, s ≤ 4 → 2*a ≤ s → a+b ≤ 4 →
        ∀ i j : Fin (blockLength s 3 a b+1),
          |(if (i.val+j.val) % 2 = 1 then 2*finitePotential N s a b c i j else 0)-
            limitingPath s a b c i j| ≤ C/(N:ℝ) := by
  obtain ⟨C,hC,N₀,herror⟩ := uniform_canonical_path_envelope c
  refine ⟨C,hC,N₀,?_⟩
  intro N hN s a b hs ha hab i j
  rw [canonical_parity_exact N s a b c (by omega)]
  exact herror N (by omega) s a b hs ha hab i j

end FiniteJohnson.FourBlocks
