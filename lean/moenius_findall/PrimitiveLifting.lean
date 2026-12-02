import GeneralRepresentation

/-! Exact raising and lowering identities for primitive Johnson vectors. -/

open scoped Matrix
namespace FiniteJohnson.PrimitiveLifting
open GroverParallel PairGram

section Chain
variable {Lv : ℕ → Type} [∀ r, Fintype (Lv r)] [∀ r, DecidableEq (Lv r)]

noncomputable def raised (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (a : ℕ) :
    (t : ℕ) → (Lv a → ℝ) → (Lv (a+t) → ℝ)
  | 0,x => x
  | t+1,x => U (a+t)*ᵥraised U a t x

noncomputable def ladderEigen (M : ℝ) (a t : ℕ) : ℝ :=
  (t:ℝ)*(M-2*a-t+1)

theorem raised_add (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ)
    (a t : ℕ) (x y : Lv a → ℝ) : raised U a t (x+y)=raised U a t x+raised U a t y := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [raised,ih,Matrix.mulVec_add]

theorem raised_smul (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ)
    (a t : ℕ) (c : ℝ) (x : Lv a → ℝ) : raised U a t (c • x)=c • raised U a t x := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [raised,ih,Matrix.mulVec_smul]

theorem raised_eigen (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1)
    (a : ℕ) (x : Lv a → ℝ) (hx : L U a*ᵥx=0) (t : ℕ) :
    L U (a+t)*ᵥraised U a t x=ladderEigen M a t • raised U a t x := by
  induction t with
  | zero => simpa [raised,ladderEigen] using hx
  | succ t ih =>
    change (U (a+t)*(U (a+t))ᵀ)*ᵥ(U (a+t)*ᵥraised U a t x)=_
    calc
      _ = U (a+t)*ᵥ(R U (a+t)*ᵥraised U a t x) := by
        simp [R,Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _ = U (a+t)*ᵥ((L U (a+t)+(M-2*((a+t:ℕ):ℝ)) • 1)*ᵥraised U a t x) := by rw [hcomm]
      _ = U (a+t)*ᵥ(ladderEigen M a t • raised U a t x+
          (M-2*((a+t:ℕ):ℝ)) • raised U a t x) := by
        rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,ih]
      _ = (ladderEigen M a t+(M-2*((a+t:ℕ):ℝ))) • raised U a (t+1) x := by
        rw [← add_smul,Matrix.mulVec_smul]
        rfl
      _ = _ := by
        congr 1
        unfold ladderEigen
        push_cast
        ring

theorem lower_raised (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1)
    (a : ℕ) (x : Lv a → ℝ) (hx : L U a*ᵥx=0) (t : ℕ) :
    (U (a+t))ᵀ*ᵥraised U a (t+1) x=
      (((t:ℝ)+1)*(M-2*a-t)) • raised U a t x := by
  change (U (a+t))ᵀ*ᵥ(U (a+t)*ᵥraised U a t x)=_
  rw [Matrix.mulVec_mulVec]
  change R U (a+t)*ᵥraised U a t x=_
  rw [hcomm,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    raised_eigen U M hcomm a x hx t,← add_smul]
  congr 1
  unfold ladderEigen
  push_cast
  ring

lemma matrix_energy {ι κ : Type} [Fintype ι] [Fintype κ]
    (U : Matrix κ ι ℝ) (x : ι → ℝ) :
    energy (U*ᵥx)=∑ i, x i*((Uᵀ)*ᵥ(U*ᵥx)) i := by
  simp only [energy,pow_two,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  calc
    _ = ∑ j, ∑ i, x i*(U j i*(∑ k, U j k*x k)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ j, x i*(U j i*(∑ k, U j k*x k)) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

noncomputable def lowerEnergy (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) :
    (r : ℕ) → (Lv r → ℝ) → ℝ
  | 0,_ => 0
  | r+1,x => energy ((U r)ᵀ*ᵥx)

lemma lowerEnergy_nonneg (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (r : ℕ) (x : Lv r → ℝ) :
    0 ≤ lowerEnergy U r x := by
  cases r with
  | zero => simp [lowerEnergy]
  | succ r => exact energy_nonneg _

/-- The commutator gives an exact norm balance before choosing a basis. -/
theorem up_energy_balance (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1) (r : ℕ) (x : Lv r → ℝ) :
    energy (U r*ᵥx)=lowerEnergy U r x+(M-2*(r:ℝ))*energy x := by
  have hL : (∑ i, x i*(L U r*ᵥx) i)=lowerEnergy U r x := by
    cases r with
    | zero => simp [L,lowerEnergy]
    | succ r =>
      have h := matrix_energy (U r)ᵀ x
      simpa only [Matrix.transpose_transpose,Matrix.mulVec_mulVec,L,lowerEnergy] using h.symm
  rw [matrix_energy]
  simp only [Matrix.mulVec_mulVec]
  change (∑ i, x i*(R U r*ᵥx) i)=_
  rw [hcomm,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  rw [hL]
  congr 1
  simp only [energy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma energy_eq_zero_iff {ι : Type} [Fintype ι] (x : ι → ℝ) : energy x=0 ↔ x=0 := by
  constructor
  · intro h
    funext i
    have hi : (x i)^2 ≤ energy x := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hz : (x i)^2=0 := by rw [h] at hi; nlinarith [sq_nonneg (x i)]
    simpa using sq_eq_zero_iff.mp hz
  · intro h
    simp [h,energy]

theorem up_injective (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1) (r : ℕ) (hr : 2*(r:ℝ) < M) :
    Function.Injective (fun x => U r*ᵥx) := by
  intro x y hxy
  change U r*ᵥx=U r*ᵥy at hxy
  have hzero : U r*ᵥ(x-y)=0 := by rw [Matrix.mulVec_sub,hxy,sub_self]
  have he := up_energy_balance U M hcomm r (x-y)
  rw [hzero] at he
  have hh : energy (x-y)=0 := by
    have hn := lowerEnergy_nonneg U r (x-y)
    have hp := energy_nonneg (x-y)
    have he0 : energy (0 : Lv (r+1) → ℝ)=0 := by simp [energy]
    rw [he0] at he
    nlinarith
  exact sub_eq_zero.mp ((energy_eq_zero_iff _).mp hh)

theorem raised_energy_step (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1)
    (a : ℕ) (x : Lv a → ℝ) (hx : L U a*ᵥx=0) (t : ℕ) :
    energy (raised U a (t+1) x)=((t:ℝ)+1)*(M-2*a-t)*energy (raised U a t x) := by
  change energy (U (a+t)*ᵥraised U a t x)=_
  rw [matrix_energy]
  change (∑ i, raised U a t x i*((U (a+t))ᵀ*ᵥraised U a (t+1) x) i)=_
  rw [lower_raised U M hcomm a x hx t]
  simp only [Pi.smul_apply,smul_eq_mul,energy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem raised_energy (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1)
    (a : ℕ) (x : Lv a → ℝ) (hx : L U a*ᵥx=0) (t : ℕ) :
    energy (raised U a t x)=(∏ i ∈ Finset.range t, ((i:ℝ)+1)*(M-2*a-i))*energy x := by
  induction t with
  | zero => simp [raised]
  | succ t ih =>
    rw [raised_energy_step U M hcomm a x hx t,ih,Finset.prod_range_succ]
    ring

lemma energy_add {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    energy (x+y)=energy x+energy y+2*(x ⬝ᵥ y) := by
  simp only [energy,dotProduct,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- All pairwise inner products scale by the same ladder factor. -/
theorem raised_inner (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1)
    (a : ℕ) (x y : Lv a → ℝ) (hx : L U a*ᵥx=0) (hy : L U a*ᵥy=0) (t : ℕ) :
    raised U a t x ⬝ᵥ raised U a t y=
      (∏ i ∈ Finset.range t, ((i:ℝ)+1)*(M-2*a-i))*(x ⬝ᵥ y) := by
  have hxy : L U a*ᵥ(x+y)=0 := by rw [Matrix.mulVec_add,hx,hy,add_zero]
  have hh := raised_energy U M hcomm a (x+y) hxy t
  rw [raised_add,energy_add,energy_add] at hh
  have h₁ := raised_energy U M hcomm a x hx t
  have h₂ := raised_energy U M hcomm a y hy t
  nlinarith [hh,h₁,h₂]

theorem ladder_factor_pos (M : ℝ) (a t : ℕ) (h : 2*(a:ℝ)+t ≤ M) :
    0 < ∏ i ∈ Finset.range t, ((i:ℝ)+1)*(M-2*a-i) := by
  apply Finset.prod_pos
  intro i hi
  have hi' : (i:ℝ) < t := by exact_mod_cast Finset.mem_range.mp hi
  exact mul_pos (by positivity) (by linarith)

end Chain

theorem distinct_symmetric_eigenvectors_orthogonal {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (x y : ι → ℝ) (lam mu : ℝ)
    (hx : A*ᵥx=lam • x) (hy : A*ᵥy=mu • y) (hne : lam ≠ mu) : x ⬝ᵥ y=0 := by
  have h := hA.dotProduct_mulVec_comm (x := x) (y := y)
  rw [hx,hy] at h
  simp only [dotProduct_smul,smul_eq_mul,dotProduct_comm] at h
  have hz : (lam-mu)*(x ⬝ᵥ y)=0 := by nlinarith [h]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem johnson_chain_comm (α : Type) [Fintype α] [DecidableEq α] (r : ℕ) :
    R (up α) r=L (up α) r+((Fintype.card α:ℝ)-2*(r:ℝ)) • 1 := by
  cases r with
  | zero =>
    have h := down_up_zero α
    have hL : L (up α) 0=0 := rfl
    have hR : R (up α) 0=(up α 0)ᵀ*up α 0 := rfl
    rw [hL,hR,h]
    simp
  | succ r =>
    have h := up_down_comm α r
    have hL : L (up α) (r+1)=up α r*(up α r)ᵀ := rfl
    have hR : R (up α) (r+1)=(up α (r+1))ᵀ*up α (r+1) := rfl
    rw [hL,hR,show (Fintype.card α:ℝ)-2*((r+1:ℕ):ℝ)=
      (Fintype.card α:ℝ)-2*((r:ℝ)+1) by push_cast; ring]
    exact sub_eq_iff_eq_add'.mp h

theorem johnson_primitive_energy (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (x : lev α a → ℝ) (hx : L (up α) a*ᵥx=0) :
    energy (raised (up α) a t x)=
      (∏ i ∈ Finset.range t, ((i:ℝ)+1)*((Fintype.card α:ℝ)-2*a-i))*energy x :=
  raised_energy (up α) (Fintype.card α) (johnson_chain_comm α) a x hx t

end FiniteJohnson.PrimitiveLifting
