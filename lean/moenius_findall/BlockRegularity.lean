import ObjectiveFour
import GeneralRepresentation
import TriangularCalculus

/-! Smooth regularization of the finite Johnson blocks.

The exact complete-subset-space decomposition is a separate obligation.
This module treats the finite matrices, and never assumes that a list of
blocks already spans the subset space.
-/

open Filter Topology
open scoped Matrix
namespace FiniteJohnson.FourBlocks
open GroverParallel JointFindAllCore AsymptoticFour GeneralRepresentation

/-- A finite family of differentiable errors vanishing at zero has one
uniform entrywise C/N envelope along natural address sizes. -/
theorem uniform_reciprocal_envelope {ι : Type} [Fintype ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, DifferentiableAt ℝ (f i) 0)
    (hzero : ∀ i, f i 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i, |f i (1/(N:ℝ))| ≤ C/(N:ℝ) := by
  classical
  have hbound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ x : ℝ in 𝓝 0, |f i x| ≤ C*|x| := by
    intro i
    have h := (hf i).hasDerivAt.isBigO_sub
    obtain ⟨C,hC,hbound⟩ := h.exists_pos
    refine ⟨C,hC.le,?_⟩
    simpa [hzero i, Real.norm_eq_abs] using hbound.bound
  choose C hC hbound using hbound
  have hsum : ∀ i, C i ≤ ∑ j, C j := by
    intro i
    exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hall : ∀ᶠ x : ℝ in 𝓝 0, ∀ i, |f i x| ≤ C i*|x| := by
    rw [Filter.eventually_all]
    exact hbound
  have hinv : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hinv.eventually hall)
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j),N₀,?_⟩
  intro N hN i
  have h := hN₀ N hN i
  have hp : (0:ℝ) ≤ 1/(N:ℝ) := by positivity
  calc
    |f i (1/(N:ℝ))| ≤ C i*|1/(N:ℝ)| := h
    _ ≤ (∑ j, C j)*|1/(N:ℝ)| := mul_le_mul_of_nonneg_right (hsum i) (abs_nonneg _)
    _ = _ := by rw [abs_of_nonneg hp]; ring

noncomputable def node (j : ℕ) (x : ℝ) : ℝ :=
  4-(j:ℝ)+x*((j:ℝ)^2-j-16)

noncomputable def tail (c : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico j 4, c i*normalizedDelta i x

noncomputable def diagonalEntry (s a b t : ℕ) (x : ℝ) : ℝ :=
  let p : ℝ := a+t
  4-p-b+x*(p*(s-p)-(4-p)*(s+4-p)-a*(s-a+1)+b*(s+b-1))

noncomputable def edgeEntry (s a b t : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (((t:ℝ)+1)*((s:ℝ)-2*a-t)*(4-a-b-t)*
    (1-((s:ℝ)+b+3-a-t)*x))

/-- Conjugating the normalized symmetric Jacobi block by a parity-dependent
diagonal removes sqrt(x). Its odd-to-even polynomial entries are regular at 0.
-/
noncomputable def regularized (s a b : ℕ) (x : ℝ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  fun i j => if i=j then diagonalEntry s a b i.val x
    else if i.val+1=j.val ∨ j.val+1=i.val then
      edgeEntry s a b (min i.val j.val) x*(if i.val % 2 = 0 then x else 1)
    else 0

noncomputable def factor {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (j k : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (node j x-node k x)⁻¹ • (B x-node k x • 1)

noncomputable def basisProduct {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (((List.range 5).filter (fun k => k ≠ j)).map (fun k => factor B j k x)).prod

noncomputable def interpolated {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (c : ℕ → ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j ∈ Finset.range 5, tail c j x • basisProduct B j x

noncomputable def parityBlock (s a b : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  fun i j => if (i.val+j.val) % 2 = 1 then
    2*(if i.val % 2 = 1 then interpolated (regularized s a b) c x i j
      else interpolated (regularized s a b) c x j i) else 0

lemma node_differentiable (j : ℕ) : DifferentiableAt ℝ (node j) 0 := by
  unfold node
  fun_prop

lemma node_ne_at_zero {j k : ℕ} (hjk : j ≠ k) : node j 0-node k 0 ≠ 0 := by
  simp only [node,zero_mul,add_zero]
  have h : (j:ℝ) ≠ (k:ℝ) := by exact_mod_cast hjk
  intro hz
  apply h
  linarith

lemma tail_differentiable (c : ℕ → ℝ) (j : ℕ) : DifferentiableAt ℝ (tail c j) 0 := by
  unfold tail
  apply DifferentiableAt.fun_sum
  intro i hi
  have hi' : i < 4 := (Finset.mem_Ico.mp hi).2
  interval_cases i <;> unfold normalizedDelta <;> fun_prop (disch := norm_num)

lemma edge_differentiable {s a b t : ℕ} (ha : 2*a ≤ s) (ht : t < blockLength s 3 a b) :
    DifferentiableAt ℝ (edgeEntry s a b t) 0 := by
  have hts : t < s-2*a := lt_of_lt_of_le ht (min_le_left _ _)
  have htr : t < 4-(a+b) := lt_of_lt_of_le ht (min_le_right _ _)
  have h₁ : (0:ℝ) < (s:ℝ)-2*a-t := by
    have h : 2*a+t < s := by omega
    have hh : (2:ℝ)*a+t < s := by exact_mod_cast h
    linarith
  have h₂ : (0:ℝ) < 4-(a:ℝ)-b-t := by
    have h : a+b+t < 4 := by omega
    have hh : (a:ℝ)+b+t < 4 := by exact_mod_cast h
    linarith
  unfold edgeEntry
  fun_prop (disch := simp only [mul_zero,sub_zero, mul_one]; positivity)

lemma regularized_differentiable {s a b : ℕ} (ha : 2*a ≤ s)
    (i j : Fin (blockLength s 3 a b+1)) :
    DifferentiableAt ℝ (fun x => regularized s a b x i j) 0 := by
  by_cases hij : i=j
  · simp only [regularized,if_pos hij]
    unfold diagonalEntry
    fun_prop
  · by_cases hadj : i.val+1=j.val ∨ j.val+1=i.val
    · have hmin : min i.val j.val < blockLength s 3 a b := by
        have hi := i.isLt
        have hj := j.isLt
        rcases hadj with h | h
        · rw [min_eq_left (by omega)]
          omega
        · rw [min_eq_right (by omega)]
          omega
      have he := edge_differentiable ha hmin
      simp only [regularized,if_neg hij,if_pos hadj]
      split_ifs <;> fun_prop
    · simp only [regularized,if_neg hij,if_neg hadj]
      fun_prop

lemma matrix_mul_differentiable {n : ℕ}
    (A B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) 0)
    (hB : ∀ i j, DifferentiableAt ℝ (fun x => B x i j) 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun x => (A x*B x) i j) 0 := by
  simp only [Matrix.mul_apply]
  apply DifferentiableAt.fun_sum
  intro k _
  exact (hA i k).mul (hB k j)

lemma factor_differentiable {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i l, DifferentiableAt ℝ (fun x => B x i l) 0)
    {j k : ℕ} (hjk : j ≠ k) (i l : Fin n) :
    DifferentiableAt ℝ (fun x => factor B j k x i l) 0 := by
  have hden := node_ne_at_zero hjk
  simp only [node,zero_mul,add_zero] at hden
  simp only [factor,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,node]
  split_ifs <;> fun_prop (disch := simpa only [zero_mul,add_zero] using hden)

lemma list_product_differentiable {n : ℕ} (A : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (l : List ℕ) (hA : ∀ k ∈ l, ∀ i j, DifferentiableAt ℝ (fun x => A k x i j) 0)
    (i j : Fin n) :
    DifferentiableAt ℝ (fun x => ((l.map (fun k => A k x)).prod) i j) 0 := by
  induction l generalizing i j with
  | nil => simp only [List.map_nil,List.prod_nil]; fun_prop
  | cons k l ih =>
    simp only [List.map_cons,List.prod_cons]
    apply matrix_mul_differentiable
    · exact hA k (by simp)
    · intro u v
      exact ih (fun k hk => hA k (by simp [hk])) u v

lemma basisProduct_differentiable {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i l, DifferentiableAt ℝ (fun x => B x i l) 0) (j : ℕ) (i l : Fin n) :
    DifferentiableAt ℝ (fun x => basisProduct B j x i l) 0 := by
  apply list_product_differentiable
  intro k hk
  have hk' : k ≠ j := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hk).2
  exact factor_differentiable B hB (Ne.symm hk')

lemma interpolated_differentiable {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i l, DifferentiableAt ℝ (fun x => B x i l) 0) (c : ℕ → ℝ) (i l : Fin n) :
    DifferentiableAt ℝ (fun x => interpolated B c x i l) 0 := by
  simp only [interpolated,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply DifferentiableAt.fun_sum
  intro j _
  exact (tail_differentiable c j).mul (basisProduct_differentiable B hB j i l)

theorem parityBlock_differentiable {s a b : ℕ} (ha : 2*a ≤ s) (c : ℕ → ℝ)
    (i j : Fin (blockLength s 3 a b+1)) :
    DifferentiableAt ℝ (fun x => parityBlock s a b c x i j) 0 := by
  have hp := interpolated_differentiable (regularized s a b) (regularized_differentiable ha) c
  unfold parityBlock
  split_ifs <;> fun_prop

/-- Every canonical block has a uniform C/N envelope about its value at zero.
Identifying that value with the limiting path is kept separate. -/
theorem canonical_block_envelope {s a b : ℕ} (ha : 2*a ≤ s) (c : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i j, |parityBlock s a b c (1/(N:ℝ)) i j-parityBlock s a b c 0 i j| ≤ C/(N:ℝ) := by
  have h := uniform_reciprocal_envelope
    (fun ij : Fin (blockLength s 3 a b+1) × Fin (blockLength s 3 a b+1) =>
      fun x => parityBlock s a b c x ij.1 ij.2-parityBlock s a b c 0 ij.1 ij.2)
    (fun ij => (parityBlock_differentiable ha c ij.1 ij.2).sub_const _)
    (fun ij => sub_self _)
  obtain ⟨C,hC,N₀,hN₀⟩ := h
  exact ⟨C,hC,N₀,fun N hN i j => hN₀ N hN (i,j)⟩

lemma basisProduct_eq_aeval {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (hj : j < 5) (x : ℝ) :
    basisProduct B j x =
      Polynomial.aeval (B x) (Lagrange.basis (Finset.range 5) (fun k => node k x) j) := by
  have hr : Finset.range 5 = {0,1,2,3,4} := by decide
  interval_cases j <;>
    norm_num [basisProduct,List.range_succ,Lagrange.basis,hr,
      Lagrange.basisDivisor,factor,map_mul,map_sub,Polynomial.aeval_C,
      Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
      Finset.erase_insert,Finset.erase_insert_of_ne,Finset.erase_singleton]

lemma interpolated_eq_aeval {n : ℕ} (B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (c : ℕ → ℝ) (x : ℝ) :
    interpolated B c x = Polynomial.aeval (B x)
      (Lagrange.interpolate (Finset.range 5) (fun k => node k x) (fun k => tail c k x)) := by
  simp only [interpolated,Lagrange.interpolate_apply,map_sum,map_mul,
    Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [basisProduct_eq_aeval B j (Finset.mem_range.mp hj)]

noncomputable def bipartitePart (s a b : ℕ) :
    Matrix (Fin (blockLength s 3 a b+1)) (Fin (blockLength s 3 a b+1)) ℝ :=
  fun i j => if i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ (i.val+1=j.val ∨ j.val+1=i.val)
    then edgeEntry s a b (min i.val j.val) 0 else 0

lemma bipartitePart_diag (s a b : ℕ) (i : Fin (blockLength s 3 a b+1)) :
    bipartitePart s a b i i = 0 := by
  unfold bipartitePart
  split_ifs with h
  · omega
  · rfl

lemma bipartitePart_nil (s a b : ℕ) (i k j : Fin (blockLength s 3 a b+1)) :
    bipartitePart s a b i k*bipartitePart s a b k j = 0 := by
  unfold bipartitePart
  split_ifs with h₁ h₂ h₂ <;> try ring
  omega

lemma regularized_zero (s a b : ℕ) :
    regularized s a b 0 =
      Matrix.diagonal (fun i => node (a+b+i.val) 0)+bipartitePart s a b := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [regularized,bipartitePart_diag,Matrix.add_apply,diagonalEntry,node]
    ring
  · by_cases hadj : i.val+1=j.val ∨ j.val+1=i.val
    · by_cases hi : i.val % 2 = 0
      · have hnot : ¬(i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ (i.val+1=j.val ∨ j.val+1=i.val)) := by omega
        simp [regularized,hij,hadj,hi,Matrix.add_apply,Matrix.diagonal_apply_ne _ hij,
          bipartitePart,hnot]
      · have hyes : i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ (i.val+1=j.val ∨ j.val+1=i.val) := by omega
        simp [regularized,hij,hadj,hi,Matrix.add_apply,Matrix.diagonal_apply_ne _ hij,
          bipartitePart,hyes]
    · simp [regularized,hij,hadj,Matrix.add_apply,Matrix.diagonal_apply_ne _ hij,bipartitePart]

lemma node_zero_injective : Function.Injective (fun j : ℕ => node j 0) := by
  intro i j h
  have hh : (i:ℝ)=(j:ℝ) := by simpa [node] using h
  exact_mod_cast hh

lemma block_index_le_four {s a b : ℕ} (hab : a+b ≤ 4)
    (i : Fin (blockLength s 3 a b+1)) : a+b+i.val ≤ 4 := by
  have hi := i.isLt
  have hm := min_le_right (s-2*a) (4-(a+b))
  change i.val < min (s-2*a) (4-(a+b))+1 at hi
  omega

/-- Exact interpolation in the regularized block at zero. -/
theorem interpolated_zero_formula {s a b : ℕ} (hab : a+b ≤ 4) (c : ℕ → ℝ) :
    interpolated (regularized s a b) c 0 =
      Matrix.diagonal (fun i => tail c (a+b+i.val) 0)+
        TriangularCalculus.mask (bipartitePart s a b) (fun i j =>
          (tail c (a+b+i.val) 0-tail c (a+b+j.val) 0)/
            (node (a+b+i.val) 0-node (a+b+j.val) 0)) := by
  let q := Lagrange.interpolate (Finset.range 5) (fun k => node k 0) (fun k => tail c k 0)
  have hd : Function.Injective (fun i : Fin (blockLength s 3 a b+1) => node (a+b+i.val) 0) := by
    intro i j h
    have hh := node_zero_injective h
    apply Fin.ext
    omega
  have heval : ∀ i : Fin (blockLength s 3 a b+1), q.eval (node (a+b+i.val) 0)=tail c (a+b+i.val) 0 := by
    intro i
    exact Lagrange.eval_interpolate_at_node (fun k => tail c k 0) node_zero_injective.injOn
      (Finset.mem_range.mpr (by have := block_index_le_four hab i; omega))
  rw [interpolated_eq_aeval,regularized_zero]
  change Polynomial.aeval (Matrix.diagonal _+_) q = _
  rw [TriangularCalculus.polynomial_formula _ hd _ (bipartitePart_diag s a b) (bipartitePart_nil s a b)]
  simp only [TriangularCalculus.dividedDifference,heval]

lemma tail_sub_succ (c : ℕ → ℝ) (j : ℕ) (hj : j < 4) :
    tail c j 0-tail c (j+1) 0 = c j/(2*Real.sqrt (4-(j:ℝ))) := by
  unfold tail
  rw [Finset.sum_eq_sum_Ico_succ_bot hj]
  simp [normalizedDelta]
  ring

end FiniteJohnson.FourBlocks
