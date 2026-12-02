import OracleBridge
import Mathlib

/-! Elementary full-space Gram estimates. No spectral or spanning assumption. -/
open scoped Matrix
namespace FiniteJohnson.PairGram
open GroverParallel

abbrev ones (ι κ : Type*) : Matrix ι κ ℝ := fun _ _ => 1

def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

def total {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i

lemma energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma total_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (total x)^2 ≤ (Fintype.card ι : ℝ)*energy x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x (fun _ => (1:ℝ))
  simpa [total,energy,mul_comm] using h

lemma gram_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) (y : κ → ℝ) :
    energy (W *ᵥ y) = y ⬝ᵥ ((Wᵀ*W)*ᵥ y) := by
  simp only [energy, pow_two]
  change (W*ᵥy) ⬝ᵥ (W*ᵥy) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  exact dotProduct_comm _ _

lemma scalar_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (y : ι → ℝ) :
    y ⬝ᵥ ((a • (1 : Matrix ι ι ℝ)+b • ones ι ι)*ᵥy) =
      a*energy y+b*(total y)^2 := by
  have hj : ones ι ι*ᵥy = fun _ => total y := by
    funext i
    simp [ones,Matrix.mulVec,dotProduct,total]
  have hd : (∑ i, y i*(a*y i)) = a*energy y := by
    simp only [energy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hc : (∑ i, y i*(b*total y)) = b*(total y)^2 := by
    rw [← Finset.sum_mul]
    change total y*(b*total y)=_
    ring
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hj]
  simp only [dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib]
  rw [hd,hc]

lemma scalar_gram_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b M : ℝ) (ha : a ≤ M) (hab : a+(Fintype.card ι : ℝ)*b ≤ M)
    (y : ι → ℝ) :
    y ⬝ᵥ ((a • (1 : Matrix ι ι ℝ)+b • ones ι ι)*ᵥ y) ≤ M*energy y := by
  rw [scalar_identity]
  by_cases hb : 0 ≤ b
  · have h := mul_le_mul_of_nonneg_left (total_sq_le y) hb
    have h' := mul_le_mul_of_nonneg_right hab (energy_nonneg y)
    nlinarith
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (sq_nonneg (total y))
    have h' := mul_le_mul_of_nonneg_right ha (energy_nonneg y)
    linarith

lemma scalar_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b M : ℝ) (ha : a ≤ M) (hab : a+(Fintype.card ι : ℝ)*b ≤ M)
    (y : ι → ℝ) : a*energy y+b*(total y)^2 ≤ M*energy y := by
  by_cases hb : 0 ≤ b
  · have h := mul_le_mul_of_nonneg_left (total_sq_le y) hb
    have h' := mul_le_mul_of_nonneg_right hab (energy_nonneg y)
    nlinarith
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (sq_nonneg (total y))
    have h' := mul_le_mul_of_nonneg_right ha (energy_nonneg y)
    linarith

lemma contraction_of_scalar_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℝ) (a b M : ℝ)
    (hgram : Wᵀ*W = a • (1 : Matrix κ κ ℝ)+b • ones κ κ)
    (ha : a ≤ M) (hab : a+(Fintype.card κ : ℝ)*b ≤ M) (y : κ → ℝ) :
    energy (W*ᵥy) ≤ M*energy y := by
  rw [gram_identity, hgram]
  exact scalar_gram_bound a b M ha hab y

lemma energy_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    energy (x+y) ≤ 2*(energy x+energy y) := by
  calc
    energy (x+y) ≤ ∑ i, 2*((x i)^2+(y i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      change (x i+y i)^2 ≤ _
      nlinarith [sq_nonneg (x i-y i)]
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]; rfl

noncomputable def doubleCross {z i o : Type*} (H : Matrix i o ℝ) (r : ℝ) :
    Matrix (z ⊕ i) (o ⊕ o) ℝ
  | .inl _, _ => r
  | .inr u, .inl t => H u t
  | .inr u, .inr t => H u t

lemma double_contraction {z i o : Type*} [Fintype z] [Fintype i] [Fintype o]
    [DecidableEq o] (hz : Fintype.card z = 1) (H : Matrix i o ℝ) (r a b : ℝ)
    (hgram : Hᵀ*H = a • (1 : Matrix o o ℝ)+b • ones o o)
    (ha : 2*a ≤ 1) (hab : 2*(a+(Fintype.card o : ℝ)*(b+r^2)) ≤ 1)
    (y : o ⊕ o → ℝ) :
    energy ((doubleCross (z := z) H r)*ᵥy) ≤ energy y := by
  let u : o → ℝ := fun t => y (.inl t)+y (.inr t)
  have he : energy ((doubleCross (z := z) H r)*ᵥy) =
      energy (H*ᵥu)+r^2*(total u)^2 := by
    have hin : ∀ s : z, ((doubleCross (z := z) H r)*ᵥy) (.inl s) = r*total u := by
      intro s
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,doubleCross,total,u,
        Finset.sum_add_distrib,Finset.mul_sum]
      rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,← Finset.sum_add_distrib]
    have hout : ∀ s : i, ((doubleCross (z := z) H r)*ᵥy) (.inr s) = (H*ᵥu) s := by
      intro s
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,doubleCross,u,
        Finset.sum_add_distrib,mul_add]
    simp [energy,Fintype.sum_sum_type,hin,hout,hz,mul_pow,add_comm]
  have hg : energy (H*ᵥu) = a*energy u+b*(total u)^2 := by
    rw [gram_identity,hgram]
    exact scalar_identity a b u
  rw [he,hg]
  have hs := scalar_bound a (b+r^2) (1/2) (by linarith) (by linarith) u
  have hu := energy_add_le (fun t => y (.inl t)) (fun t => y (.inr t))
  have hy : energy y = energy (fun t => y (.inl t))+energy (fun t => y (.inr t)) := by
    simp [energy,Fintype.sum_sum_type]
  change energy u ≤ _ at hu
  rw [← hy] at hu
  nlinarith

lemma cross_le_of_contraction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) (hW : ∀ y, energy (W*ᵥy) ≤ energy y)
    (x : ι → ℝ) (y : κ → ℝ) :
    2*(∑ i, ∑ j, W i j*x i*y j) ≤ energy x+energy y := by
  have h := energy_nonneg (x-W*ᵥy)
  have heq : energy (x-W*ᵥy) = energy x+energy (W*ᵥy)-
      2*(∑ i, ∑ j, W i j*x i*y j) := by
    calc
      energy (x-W*ᵥy) = ∑ i, ((x i)^2+((W*ᵥy) i)^2-2*x i*(W*ᵥy) i) := by
        apply Finset.sum_congr rfl
        intro i _
        change (x i-(W*ᵥy) i)^2=_
        ring
      _ = energy x+energy (W*ᵥy)-2*(∑ i, x i*(W*ᵥy) i) := by
        simp only [energy,Finset.sum_sub_distrib,Finset.sum_add_distrib,
          mul_assoc,Finset.mul_sum]
      _ = _ := by
        congr 2
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [heq] at h
  linarith [hW y]

lemma bipartite_HY {ι i o : Type} [Fintype ι] [Fintype i] [Fintype o]
    (e : i ⊕ o ≃ ι) (Y : ι → ι → ℝ) (D : ι → ℝ) (W : Matrix i o ℝ)
    (hW : ∀ y, energy (W*ᵥy) ≤ energy y)
    (hii : ∀ s t, Y (e (.inl s)) (e (.inl t))-
      D (e (.inl s))*Y (e (.inl s)) (e (.inl t))*D (e (.inl t)) = 0)
    (hoo : ∀ s t, Y (e (.inr s)) (e (.inr t))-
      D (e (.inr s))*Y (e (.inr s)) (e (.inr t))*D (e (.inr t)) = 0)
    (hio : ∀ s t, Y (e (.inl s)) (e (.inr t))-
      D (e (.inl s))*Y (e (.inl s)) (e (.inr t))*D (e (.inr t)) = W s t)
    (hoi : ∀ s t, Y (e (.inr t)) (e (.inl s))-
      D (e (.inr t))*Y (e (.inr t)) (e (.inl s))*D (e (.inl s)) = W s t)
    {d : ℕ} : HY (d := d) Y D := by
  apply FiniteJohnson.HY_of_real_quadratic
  intro x
  have hsum : ∀ F : ι → ι → ℝ,
      ∑ s,∑ t,F s t = ∑ s,∑ t,F (e s) (e t) := fun F =>
    (Equiv.sum_comp e (fun s => ∑ t,F s t)).symm.trans
      (Finset.sum_congr rfl fun s _ => (Equiv.sum_comp e (fun t => F (e s) t)).symm)
  rw [hsum, ← Equiv.sum_comp e (fun s => (x s)^2)]
  simp only [Fintype.sum_sum_type,hii,hoo,hio,hoi,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero]
  have hs : (∑ t,∑ s,W s t*x (e (.inr t))*x (e (.inl s))) =
      ∑ s,∑ t,W s t*x (e (.inl s))*x (e (.inr t)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hs]
  have h := cross_le_of_contraction W hW (fun s => x (e (.inl s))) (fun t => x (e (.inr t)))
  dsimp [energy] at h
  linarith

end FiniteJohnson.PairGram
