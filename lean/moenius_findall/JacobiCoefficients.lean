import UpGram
import FiniteJacobi

/-! The exact occupancy coefficients equal the physical finite Jacobi entries. -/

open scoped Matrix
namespace FiniteJohnson.FourBlocks
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation

theorem diagonal_from_johnson_eigenvalues (s v a b : ℕ) (hN : 0 < s+v)
    (hab : a+b ≤ 4) (i : Fin (blockLength s 3 a b+1)) :
    e (s:ℝ) (a+i.val) a-(a+i.val:ℕ)+
      (e (v:ℝ) (4-(a+i.val)) b-(4-(a+i.val):ℕ))=finiteJacobi (s+v) s a b i i := by
  have hi := Nat.le_of_lt_succ i.isLt
  have hp : a+i.val ≤ 4 := by dsimp [blockLength] at hi; omega
  rw [finiteJacobi_diagonal (s+v) s a b hN]
  unfold e
  rw [Nat.cast_sub hp]
  push_cast
  ring

theorem upper_from_incidence_edges (s v a b t : ℕ) (hN : 0 < s+v)
    (ha : 2*a ≤ s) (hab : a+b ≤ 4) (ht : t < blockLength s 3 a b) :
    upEdge s (a+t) a*upEdge v (3-(a+t)) b=
      finiteJacobi (s+v) s a b ⟨t,by omega⟩ ⟨t+1,by omega⟩ := by
  have hp3 : a+t ≤ 3 := by dsimp [blockLength] at ht; omega
  have hbq : b ≤ 3-(a+t) := by dsimp [blockLength] at ht; omega
  have hts : t ≤ s-2*a := by dsimp [blockLength] at ht; omega
  have hx : (0:ℝ) ≤ ((t:ℝ)+1)*((s:ℝ)-2*a-t) := by
    have hcast : (s:ℝ)-2*a-t=((s-2*a-t:ℕ):ℝ) := by
      rw [Nat.cast_sub hts,Nat.cast_sub ha]
      push_cast
      ring
    rw [hcast]
    positivity
  rw [finiteJacobi_upper (s+v) s a b hN t ht]
  simp only [upEdge,Nat.add_sub_cancel_left,Nat.cast_sub hbq,Nat.cast_sub hp3,
    Nat.cast_add,Nat.cast_ofNat]
  rw [← Real.sqrt_mul hx]
  congr 1
  push_cast
  ring

end FiniteJohnson.FourBlocks
