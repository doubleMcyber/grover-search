import PrimitiveBasis

/-! Normalized primitive ladders on the complete subset levels. -/

open scoped Matrix
namespace FiniteJohnson.PrimitiveLifting
open GroverParallel PairGram

noncomputable def normFactor (N a t : ℕ) : ℝ :=
  ∏ i ∈ Finset.range t, ((i:ℝ)+1)*((N:ℝ)-2*a-i)

noncomputable def normalizedRaised (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (i : Fin (Module.finrank ℝ (primitiveSpace α a))) : lev α (a+t) → ℝ :=
  (1/Real.sqrt (normFactor (Fintype.card α) a t)) • raised (up α) a t (primitiveVector α a i)

lemma normFactor_pos (N a t : ℕ) (h : 2*a+t ≤ N) : 0 < normFactor N a t :=
  ladder_factor_pos (N:ℝ) a t (by exact_mod_cast h)

theorem normalizedRaised_inner (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (ht : 2*a+t ≤ Fintype.card α)
    (i j : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    normalizedRaised α a t i ⬝ᵥ normalizedRaised α a t j=if i=j then 1 else 0 := by
  have hpos := normFactor_pos (Fintype.card α) a t ht
  have hs : Real.sqrt (normFactor (Fintype.card α) a t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq := Real.sq_sqrt hpos.le
  have hinner := raised_inner (up α) (Fintype.card α) (johnson_chain_comm α)
    a (primitiveVector α a i) (primitiveVector α a j)
    (primitiveVector_ker α a i) (primitiveVector_ker α a j) t
  change _ = normFactor (Fintype.card α) a t*(primitiveVector α a i ⬝ᵥ primitiveVector α a j) at hinner
  rw [primitiveVector_inner] at hinner
  unfold normalizedRaised
  rw [smul_dotProduct,dotProduct_smul,hinner]
  simp only [smul_eq_mul]
  split_ifs <;> field_simp [hs] <;> nlinarith [hsq]

theorem normalizedRaised_eigen (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    L (up α) (a+t)*ᵥnormalizedRaised α a t i=
      ladderEigen (Fintype.card α) a t • normalizedRaised α a t i := by
  unfold normalizedRaised
  rw [Matrix.mulVec_smul,raised_eigen (up α) (Fintype.card α) (johnson_chain_comm α)
    a (primitiveVector α a i) (primitiveVector_ker α a i) t]
  simp only [smul_smul,mul_comm]

noncomputable def moveLevel (α : Type) {r s : ℕ} (h : r=s) (x : lev α r → ℝ) : lev α s → ℝ :=
  fun S => x (Equiv.cast (congrArg (fun t => lev α t) h.symm) S)

lemma moveLevel_dot (α : Type) [Fintype α] [DecidableEq α] {r s : ℕ} (h : r=s)
    (x y : lev α r → ℝ) : moveLevel α h x ⬝ᵥ moveLevel α h y=x ⬝ᵥ y := by
  subst s
  rfl

lemma moveLevel_eigen (α : Type) [Fintype α] [DecidableEq α] {r s : ℕ} (h : r=s)
    (x : lev α r → ℝ) (lam : ℝ) (hx : L (up α) r*ᵥx=lam • x) :
    L (up α) s*ᵥmoveLevel α h x=lam • moveLevel α h x := by
  subst s
  exact hx

noncomputable def levelVector (α : Type) [Fintype α] [DecidableEq α]
    (p a : ℕ) (ha : a ≤ p) (i : Fin (Module.finrank ℝ (primitiveSpace α a))) : lev α p → ℝ :=
  moveLevel α (by omega : a+(p-a)=p) (normalizedRaised α a (p-a) i)

lemma ladderEigen_eq_e (N p a : ℕ) (ha : a ≤ p) :
    ladderEigen (N:ℝ) a (p-a)=e (N:ℝ) p a := by
  unfold ladderEigen e
  rw [Nat.cast_sub ha]
  ring

theorem levelVector_eigen (α : Type) [Fintype α] [DecidableEq α]
    (p a : ℕ) (ha : a ≤ p) (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    L (up α) p*ᵥlevelVector α p a ha i=e (Fintype.card α:ℝ) p a • levelVector α p a ha i := by
  have h := moveLevel_eigen α (by omega : a+(p-a)=p) (normalizedRaised α a (p-a) i)
    (ladderEigen (Fintype.card α) a (p-a)) (normalizedRaised_eigen α a (p-a) i)
  rw [ladderEigen_eq_e _ _ _ ha] at h
  exact h

theorem levelVector_inner_same (α : Type) [Fintype α] [DecidableEq α]
    (p a : ℕ) (ha : a ≤ p) (hN : a+p ≤ Fintype.card α)
    (i j : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    levelVector α p a ha i ⬝ᵥ levelVector α p a ha j=if i=j then 1 else 0 := by
  unfold levelVector
  rw [moveLevel_dot]
  exact normalizedRaised_inner α a (p-a) (by omega) i j

lemma level_product_symmetric (α : Type) [Fintype α] [DecidableEq α] (p : ℕ) : (L (up α) p).IsSymm := by
  cases p with
  | zero => simp [L]
  | succ p =>
    change (up α p*(up α p)ᵀ)ᵀ=up α p*(up α p)ᵀ
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]

lemma eigenvalue_distinct (N p a b : ℕ) (ha : 2*a ≤ N) (hb : 2*b ≤ N) (hab : a ≠ b) :
    e (N:ℝ) p a ≠ e (N:ℝ) p b := by
  have hsum : a+b ≤ N := by omega
  have hpos : (0:ℝ) < (N:ℝ)-a-b+1 := by
    have hh : (a:ℝ)+b ≤ N := by exact_mod_cast hsum
    linarith
  have hne : (b:ℝ)-(a:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hab)
  have hid : e (N:ℝ) p a-e (N:ℝ) p b=((b:ℝ)-a)*((N:ℝ)-a-b+1) := by
    unfold e
    ring
  intro h
  have hz : ((b:ℝ)-a)*((N:ℝ)-a-b+1)=0 := by rw [← hid,h,sub_self]
  exact (mul_ne_zero hne hpos.ne') hz

theorem levelVector_inner_distinct (α : Type) [Fintype α] [DecidableEq α]
    (p a b : ℕ) (ha : a ≤ p) (hb : b ≤ p) (haN : 2*a ≤ Fintype.card α)
    (hbN : 2*b ≤ Fintype.card α) (hab : a ≠ b)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) (j : Fin (Module.finrank ℝ (primitiveSpace α b))) :
    levelVector α p a ha i ⬝ᵥ levelVector α p b hb j=0 :=
  distinct_symmetric_eigenvectors_orthogonal _ (level_product_symmetric α p) _ _ _ _
    (levelVector_eigen α p a ha i) (levelVector_eigen α p b hb j)
    (eigenvalue_distinct _ p a b haN hbN hab)

theorem sum_primitive_dimensions (α : Type) [Fintype α] [DecidableEq α]
    (k : ℕ) (hk : 2*k ≤ Fintype.card α) :
    (∑ a ∈ Finset.range (k+1), Module.finrank ℝ (primitiveSpace α a))=(Fintype.card α).choose k := by
  induction k with
  | zero => simp [primitive_dimension_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have hbalance := primitive_dimension_balance α (k+1)
    have hrank : (L (up α) (k+1)).rank=(Fintype.card α).choose k := by
      change (up α k*(up α k)ᵀ).rank=_
      rw [Matrix.rank_self_mul_transpose,up_full_rank α k (by omega)]
    rwa [hrank] at hbalance

abbrev LevelLabels (α : Type) [Fintype α] [DecidableEq α] (p : ℕ) :=
  Σ a : Fin (min p (Fintype.card α-p)+1), Fin (Module.finrank ℝ (primitiveSpace α a.val))

theorem levelLabels_card (α : Type) [Fintype α] [DecidableEq α] (p : ℕ) (hp : p ≤ Fintype.card α) :
    Fintype.card (LevelLabels α p)=(Fintype.card α).choose p := by
  classical
  simp only [LevelLabels,Fintype.card_sigma,Fintype.card_fin]
  have hk : 2*min p (Fintype.card α-p) ≤ Fintype.card α := by
    have h₁ := min_le_left p (Fintype.card α-p)
    have h₂ := min_le_right p (Fintype.card α-p)
    omega
  have hsum : (∑ x : Fin (min p (Fintype.card α-p)+1), Module.finrank ℝ (primitiveSpace α x.val))=
      ∑ a ∈ Finset.range (min p (Fintype.card α-p)+1), Module.finrank ℝ (primitiveSpace α a) := by
    convert Fin.sum_univ_eq_sum_range (fun a => Module.finrank ℝ (primitiveSpace α a))
      (min p (Fintype.card α-p)+1) using 1 <;> rfl
  rw [hsum,sum_primitive_dimensions α _ hk]
  by_cases h : p ≤ Fintype.card α-p
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    exact Nat.choose_symm hp

noncomputable def labelVector (α : Type) [Fintype α] [DecidableEq α] (p : ℕ)
    (z : LevelLabels α p) : EuclideanSpace ℝ (lev α p) :=
  WithLp.toLp 2 (levelVector α p z.1.val
    (by have := z.1.isLt; have := min_le_left p (Fintype.card α-p); omega) z.2)

lemma inner_toLp_real {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y)=x ⬝ᵥ y := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

theorem labelVector_orthonormal (α : Type) [Fintype α] [DecidableEq α] (p : ℕ)
    (hp : p ≤ Fintype.card α) : Orthonormal ℝ (labelVector α p) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a,i⟩ ⟨b,j⟩
  simp only [labelVector,inner_toLp_real]
  have ha := a.isLt
  have hb := b.isLt
  have hk₁ := min_le_left p (Fintype.card α-p)
  have hk₂ := min_le_right p (Fintype.card α-p)
  by_cases hab : a=b
  · subst b
    rw [levelVector_inner_same α p a.val _ (by omega)]
    simp
  · have hab' : a.val ≠ b.val := by intro h; exact hab (Fin.ext h)
    rw [levelVector_inner_distinct α p a.val b.val _ _ (by omega) (by omega) hab']
    have hne : (Sigma.mk a i : LevelLabels α p) ≠ Sigma.mk b j := by
      intro h
      exact hab (congrArg Sigma.fst h)
    simp [hne]

/-- A complete basis, including every primitive degree at the requested level. -/
noncomputable def levelBasis (α : Type) [Fintype α] [DecidableEq α] (p : ℕ)
    (hp : p ≤ Fintype.card α) : OrthonormalBasis (LevelLabels α p) ℝ (EuclideanSpace ℝ (lev α p)) :=
  OrthonormalBasis.mk (labelVector_orthonormal α p hp)
    ((labelVector_orthonormal α p hp).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_euclideanSpace,Fintype.card_finset_len]; exact levelLabels_card α p hp)).ge

@[simp] theorem levelBasis_apply (α : Type) [Fintype α] [DecidableEq α] (p : ℕ)
    (hp : p ≤ Fintype.card α) (i : LevelLabels α p) : levelBasis α p hp i=labelVector α p i := by
  simp [levelBasis]

lemma normFactor_succ (N a t : ℕ) :
    normFactor N a (t+1)=normFactor N a t*(((t:ℝ)+1)*((N:ℝ)-2*a-t)) := by
  simp only [normFactor,Finset.prod_range_succ]

theorem normalizedRaised_up (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (ht : 2*a+t+1 ≤ Fintype.card α)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    up α (a+t)*ᵥnormalizedRaised α a t i=
      Real.sqrt (((t:ℝ)+1)*((Fintype.card α:ℝ)-2*a-t)) • normalizedRaised α a (t+1) i := by
  have hP := normFactor_pos (Fintype.card α) a t (by omega)
  have hLam : (0:ℝ) < ((t:ℝ)+1)*((Fintype.card α:ℝ)-2*a-t) := by
    have hh : 2*(a:ℝ)+t+1 ≤ Fintype.card α := by exact_mod_cast ht
    exact mul_pos (by positivity) (by linarith)
  have hrootP := (Real.sqrt_pos.mpr hP).ne'
  have hrootLam := (Real.sqrt_pos.mpr hLam).ne'
  unfold normalizedRaised
  rw [Matrix.mulVec_smul,normFactor_succ,Real.sqrt_mul hP.le]
  change (1/Real.sqrt (normFactor (Fintype.card α) a t)) • raised (up α) a (t+1) (primitiveVector α a i)=_
  rw [smul_smul]
  congr 1
  field_simp [hrootP,hrootLam]

theorem normalizedRaised_down (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (ht : 2*a+t+1 ≤ Fintype.card α)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    (up α (a+t))ᵀ*ᵥnormalizedRaised α a (t+1) i=
      Real.sqrt (((t:ℝ)+1)*((Fintype.card α:ℝ)-2*a-t)) • normalizedRaised α a t i := by
  have hP := normFactor_pos (Fintype.card α) a t (by omega)
  have hLam : (0:ℝ) < ((t:ℝ)+1)*((Fintype.card α:ℝ)-2*a-t) := by
    have hh : 2*(a:ℝ)+t+1 ≤ Fintype.card α := by exact_mod_cast ht
    exact mul_pos (by positivity) (by linarith)
  have hrootP := (Real.sqrt_pos.mpr hP).ne'
  have hrootLam := (Real.sqrt_pos.mpr hLam).ne'
  have hsq := Real.sq_sqrt hLam.le
  unfold normalizedRaised
  rw [Matrix.mulVec_smul,lower_raised (up α) (Fintype.card α) (johnson_chain_comm α)
    a (primitiveVector α a i) (primitiveVector_ker α a i) t,normFactor_succ,Real.sqrt_mul hP.le]
  rw [smul_smul,smul_smul]
  congr 1
  field_simp [hrootP,hrootLam] <;> nlinarith [hsq]

end FiniteJohnson.PrimitiveLifting
