import LadderBasis

/-! Exact Johnson and incidence actions in the complete primitive ladders. -/

open scoped Matrix
namespace FiniteJohnson.PrimitiveLifting
open GroverParallel PairGram

lemma johnson_eq_level (α : Type) [Fintype α] [DecidableEq α] (p : ℕ) :
    johnson α p=L (up α) p-(p:ℝ) • 1 := by
  cases p with
  | zero =>
    ext S T
    simp [johnson,L]
  | succ p =>
    rw [johnson_eq α p]
    simp only [L,Nat.cast_add,Nat.cast_one]

theorem johnson_level_eigen (α : Type) [Fintype α] [DecidableEq α]
    (p a : ℕ) (ha : a ≤ p) (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    johnson α p*ᵥlevelVector α p a ha i=
      (e (Fintype.card α:ℝ) p a-(p:ℝ)) • levelVector α p a ha i := by
  rw [johnson_eq_level,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    levelVector_eigen,← sub_smul]

theorem up_eigen {Lv : ℕ → Type} [∀ r, Fintype (Lv r)] [∀ r, DecidableEq (Lv r)]
    (U : ∀ r, Matrix (Lv (r+1)) (Lv r) ℝ) (M : ℝ)
    (hcomm : ∀ r, R U r=L U r+(M-2*(r:ℝ)) • 1)
    (p : ℕ) (x : Lv p → ℝ) (lam : ℝ) (hx : L U p*ᵥx=lam • x) :
    L U (p+1)*ᵥ(U p*ᵥx)=(lam+M-2*(p:ℝ)) • (U p*ᵥx) := by
  calc
    _ = U p*ᵥ(R U p*ᵥx) := by simp [L,R,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    _ = U p*ᵥ(lam • x+(M-2*(p:ℝ)) • x) := by
      rw [hcomm,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hx]
    _ = _ := by rw [← add_smul,Matrix.mulVec_smul]; congr 1; ring

lemma e_succ (N : ℝ) (p a : ℕ) : e N p a+N-2*(p:ℝ)=e N (p+1) a := by
  unfold e
  push_cast
  ring

@[simp] lemma moveLevel_refl (α : Type) (r : ℕ) (h : r=r) (x : lev α r → ℝ) : moveLevel α h x=x := by
  cases h
  rfl

lemma moveLevel_of_heq (α : Type) {r s : ℕ} (h : r=s) (x : lev α r → ℝ) (y : lev α s → ℝ)
    (hxy : HEq x y) : moveLevel α h x=y := by
  cases h
  cases hxy
  rfl

lemma levelVector_at_sum (α : Type) [Fintype α] [DecidableEq α]
    (a t : ℕ) (ha : a ≤ a+t) (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    levelVector α (a+t) a ha i=normalizedRaised α a t i := by
  unfold levelVector
  apply moveLevel_of_heq
  have he : a+t-a=t := by omega
  rw [he]

theorem levelVector_up (α : Type) [Fintype α] [DecidableEq α]
    (p a : ℕ) (ha : a ≤ p) (hN : a+p+1 ≤ Fintype.card α)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    up α p*ᵥlevelVector α p a ha i=
      Real.sqrt ((((p-a:ℕ):ℝ)+1)*((Fintype.card α:ℝ)-2*a-((p-a:ℕ):ℝ))) •
        levelVector α (p+1) a (by omega) i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h := normalizedRaised_up α a t (by omega) i
  rw [levelVector_at_sum α a t ha i]
  erw [levelVector_at_sum α a (t+1) (by omega) i]
  simpa only [Nat.add_sub_cancel_left] using h

theorem levelVector_up_inner_same (α : Type) [Fintype α] [DecidableEq α]
    (p a : ℕ) (ha : a ≤ p) (hN : a+p+1 ≤ Fintype.card α)
    (i j : Fin (Module.finrank ℝ (primitiveSpace α a))) :
    levelVector α (p+1) a (by omega) i ⬝ᵥ (up α p*ᵥlevelVector α p a ha j)=
      Real.sqrt ((((p-a:ℕ):ℝ)+1)*((Fintype.card α:ℝ)-2*a-((p-a:ℕ):ℝ)))*
        (if i=j then 1 else 0) := by
  rw [levelVector_up α p a ha hN j,dotProduct_smul,smul_eq_mul,
    levelVector_inner_same α (p+1) a (by omega) (by omega)]

theorem levelVector_up_inner_distinct (α : Type) [Fintype α] [DecidableEq α]
    (p a b : ℕ) (ha : a ≤ p+1) (hb : b ≤ p) (haN : 2*a ≤ Fintype.card α)
    (hbN : 2*b ≤ Fintype.card α) (hab : a ≠ b)
    (i : Fin (Module.finrank ℝ (primitiveSpace α a))) (j : Fin (Module.finrank ℝ (primitiveSpace α b))) :
    levelVector α (p+1) a ha i ⬝ᵥ (up α p*ᵥlevelVector α p b hb j)=0 := by
  have hup := up_eigen (up α) (Fintype.card α) (johnson_chain_comm α) p
    (levelVector α p b hb j) (e (Fintype.card α:ℝ) p b) (levelVector_eigen α p b hb j)
  rw [e_succ] at hup
  exact distinct_symmetric_eigenvectors_orthogonal _ (level_product_symmetric α (p+1)) _ _ _ _
    (levelVector_eigen α (p+1) a ha i) hup (eigenvalue_distinct _ _ a b haN hbN hab)

end FiniteJohnson.PrimitiveLifting
