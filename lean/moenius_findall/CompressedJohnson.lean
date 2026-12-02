import SectorAction
import FiniteJacobi

/-! Exact Johnson entries in the complete tensor basis. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks

lemma labelVector_inner (α : Type) [Fintype α] [DecidableEq α]
    (p : ℕ) (hp : p ≤ Fintype.card α) (i j : LevelLabels α p) :
    (fun S => labelVector α p i S) ⬝ᵥ(fun S => labelVector α p j S)=if i=j then 1 else 0 := by
  simpa only [euclidean_inner_eq_dot] using orthonormal_iff_ite.mp (labelVector_orthonormal α p hp) i j

lemma labelVector_johnson (α : Type) [Fintype α] [DecidableEq α]
    (p : ℕ) (i : LevelLabels α p) :
    johnson α p*ᵥ(fun S => labelVector α p i S)=
      (e (Fintype.card α:ℝ) p i.1.val-(p:ℝ)) • (fun S => labelVector α p i S) := by
  unfold labelVector
  simp only [PiLp.toLp_apply]
  exact johnson_level_eigen α p i.1.val (by
    have h := i.1.isLt
    have hm := min_le_left p (Fintype.card α-p)
    omega) i.2

lemma transpose_dot {α β : Type} [Fintype α] [Fintype β]
    (U : Matrix β α ℝ) (x : α → ℝ) (y : β → ℝ) : x ⬝ᵥ(Uᵀ*ᵥy)=y ⬝ᵥ(U*ᵥx) := by
  simp only [dotProduct,Matrix.mulVec,Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem joined_adjacent_bilinear (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p q : ℕ) (hpq : p+q+1=4)
    (u : lev α (p+1) → ℝ) (v : lev β q → ℝ)
    (w : lev α p → ℝ) (z : lev β (q+1) → ℝ) :
    (∑ S : lev α (p+1), ∑ T : lev β q, (u S*v T)*
      (∑ U : lev α p, ∑ V : lev β (q+1),
        johnson (α ⊕ β) 4 (join4 (by omega) S T) (join4 (by omega) U V)*(w U*z V)))=
      (u ⬝ᵥ(up α p*ᵥw))*(v ⬝ᵥ((up β q)ᵀ*ᵥz)) := by
  have hinner : ∀ S : lev α (p+1), ∀ T : lev β q,
      (∑ U : lev α p, ∑ V : lev β (q+1),
        (up α p S U*up β q V T)*(w U*z V))=(up α p*ᵥw) S*((up β q)ᵀ*ᵥz) T := by
    intro S T
    exact product_kernel_sum (up α p) (up β q)ᵀ w z S T
  simp only [johnson_adjacent_level hpq,hinner]
  exact product_dot_sum u _ v _

/-- The same primitive pair has the exact product of the two ladder edges. -/
theorem joined_adjacent_primitive_same (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p q a b : ℕ) (hpq : p+q+1=4) (ha : a ≤ p) (hb : b ≤ q)
    (haN : a+p+1 ≤ Fintype.card α) (hbN : b+q+1 ≤ Fintype.card β)
    (i k : Fin (Module.finrank ℝ (primitiveSpace α a)))
    (j l : Fin (Module.finrank ℝ (primitiveSpace β b))) :
    (∑ S : lev α (p+1), ∑ T : lev β q,
      (levelVector α (p+1) a (by omega) i S*levelVector β q b hb j T)*
      (∑ U : lev α p, ∑ V : lev β (q+1),
        johnson (α ⊕ β) 4 (join4 (by omega) S T) (join4 (by omega) U V)*
          (levelVector α p a ha k U*levelVector β (q+1) b (by omega) l V)))=
      (Real.sqrt ((((p-a:ℕ):ℝ)+1)*((Fintype.card α:ℝ)-2*a-((p-a:ℕ):ℝ)))*
        (if i=k then 1 else 0))*
      (Real.sqrt ((((q-b:ℕ):ℝ)+1)*((Fintype.card β:ℝ)-2*b-((q-b:ℕ):ℝ)))*
        (if l=j then 1 else 0)) := by
  calc
    _ = (levelVector α (p+1) a (by omega) i ⬝ᵥ(up α p*ᵥlevelVector α p a ha k))*
        (levelVector β q b hb j ⬝ᵥ((up β q)ᵀ*ᵥlevelVector β (q+1) b (by omega) l)) :=
      joined_adjacent_bilinear α β p q hpq _ _ _ _
    _ = _ := by
      rw [transpose_dot (up β q) _ _,levelVector_up_inner_same α p a ha haN,
        levelVector_up_inner_same β q b hb hbN]

theorem joined_adjacent_query_orthogonal (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p q a a' : ℕ) (hpq : p+q+1=4) (ha : a ≤ p+1) (ha' : a' ≤ p)
    (haN : 2*a ≤ Fintype.card α) (haN' : 2*a' ≤ Fintype.card α) (hne : a ≠ a')
    (i : Fin (Module.finrank ℝ (primitiveSpace α a)))
    (k : Fin (Module.finrank ℝ (primitiveSpace α a')))
    (v : lev β q → ℝ) (z : lev β (q+1) → ℝ) :
    (∑ S : lev α (p+1), ∑ T : lev β q, (levelVector α (p+1) a ha i S*v T)*
      (∑ U : lev α p, ∑ V : lev β (q+1),
        johnson (α ⊕ β) 4 (join4 (by omega) S T) (join4 (by omega) U V)*
          (levelVector α p a' ha' k U*z V)))=0 := by
  erw [joined_adjacent_bilinear α β p q hpq,
    levelVector_up_inner_distinct α p a a' ha ha' haN haN' hne]
  ring

theorem joined_adjacent_complement_orthogonal (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p q b b' : ℕ) (hpq : p+q+1=4) (hb : b ≤ q) (hb' : b' ≤ q+1)
    (hbN : 2*b ≤ Fintype.card β) (hbN' : 2*b' ≤ Fintype.card β) (hne : b' ≠ b)
    (j : Fin (Module.finrank ℝ (primitiveSpace β b)))
    (l : Fin (Module.finrank ℝ (primitiveSpace β b')))
    (u : lev α (p+1) → ℝ) (w : lev α p → ℝ) :
    (∑ S : lev α (p+1), ∑ T : lev β q, (u S*levelVector β q b hb j T)*
      (∑ U : lev α p, ∑ V : lev β (q+1),
        johnson (α ⊕ β) 4 (join4 (by omega) S T) (join4 (by omega) U V)*
          (w U*levelVector β (q+1) b' hb' l V)))=0 := by
  rw [joined_adjacent_bilinear α β p q hpq,
    transpose_dot (up β q) (levelVector β q b hb j) (levelVector β (q+1) b' hb' l),
    levelVector_up_inner_distinct β q b' b hb' hb hbN' hbN hne]
  ring

theorem compressed_johnson_same (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p : Fin (min (Fintype.card α) 4+1))
    (i j : LevelLabels α p.val × LevelLabels β (4-p.val)) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) ⟨p,i⟩ ⟨p,j⟩=
      (e (Fintype.card α:ℝ) p.val j.1.1.val-p.val+
        (e (Fintype.card β:ℝ) (4-p.val) j.2.1.val-(4-p.val:ℕ)))*
          (if i=j then 1 else 0) := by
  have hpα : p.val ≤ Fintype.card α := by
    have h := p.isLt
    have hm := min_le_left (Fintype.card α) 4
    omega
  have hpβ : 4-p.val ≤ Fintype.card β := by omega
  unfold matrixInSplitBasis
  rw [actualBasis_sector α β hβ p i,actualBasis_sector α β hβ p j,dotProduct,sector_sum]
  simp only [johnson_sector_same,mul_add,Finset.sum_add_distrib]
  rw [product_dot_sum,product_dot_sum,labelVector_johnson,labelVector_johnson]
  rw [dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  simp only [labelVector_inner α p.val hpα,labelVector_inner β (4-p.val) hpβ]
  have hd : (if i.1=j.1 then (1:ℝ) else 0)*(if i.2=j.2 then (1:ℝ) else 0)=if i=j then 1 else 0 := by
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    by_cases h₁ : i=j <;> by_cases h₂ : k=l <;> simp [h₁,h₂]
  calc
    _ = (e (Fintype.card α:ℝ) p.val j.1.1.val-p.val+
        (e (Fintype.card β:ℝ) (4-p.val) j.2.1.val-(4-p.val:ℕ)))*
          ((if i.1=j.1 then (1:ℝ) else 0)*(if i.2=j.2 then (1:ℝ) else 0)) := by ring
    _ = _ := by rw [hd]

theorem compressed_johnson_nonadjacent (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hβ : 4 ≤ Fintype.card β) (p q : Fin (min (Fintype.card α) 4+1))
    (hpq : p.val+1 < q.val ∨ q.val+1 < p.val)
    (i : LevelLabels α p.val × LevelLabels β (4-p.val))
    (j : LevelLabels α q.val × LevelLabels β (4-q.val)) :
    matrixInSplitBasis α β hβ (johnson (α ⊕ β) 4) ⟨p,i⟩ ⟨q,j⟩=0 := by
  rw [matrixInSplitBasis_entry]
  have hp : p.val+(4-p.val)=4 := by
    have h := p.isLt
    have hm := min_le_right (Fintype.card α) 4
    omega
  have hq : q.val+(4-q.val)=4 := by
    have h := q.isLt
    have hm := min_le_right (Fintype.card α) 4
    omega
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro T _
  have he : ∀ U V, johnson (α ⊕ β) 4 (joinSplit 4 ⟨p,S,T⟩) (joinSplit 4 ⟨q,U,V⟩)=0 := by
    intro U V
    change johnson (α ⊕ β) 4 (join4 hp S T) (join4 hq U V)=0
    exact johnson_nonadjacent_level hp hq hpq S T U V
  simp only [he,zero_mul,Finset.sum_const_zero,mul_zero]

end FiniteJohnson.Occupancy
