import SplitAction
import PathIdentification

/-! Grouping the complete tensor coordinates into the required path lengths. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks

abbrev Blocks (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :=
  Σ ab : {ab : Fin 3 × Fin 5 // 2*ab.1.val ≤ Fintype.card α ∧ ab.1.val+ab.2.val ≤ 4},
    Fin (Module.finrank ℝ (primitiveSpace α ab.1.1.val)) × Fin (Module.finrank ℝ (primitiveSpace β ab.1.2.val))

def blockA (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (z : Blocks α β) : ℕ := z.1.1.1.val
def blockB (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (z : Blocks α β) : ℕ := z.1.1.2.val

abbrev ChainLabels (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :=
  Σ z : Blocks α β, Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1)

noncomputable def chainToSplit (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (z : ChainLabels α β) : SplitLabels α β := by
  let a := blockA α β z.1
  let b := blockB α β z.1
  let p := a+z.2.val
  have ha : 2*a ≤ Fintype.card α := z.1.1.2.1
  have hab : a+b ≤ 4 := z.1.1.2.2
  have ht : z.2.val ≤ min (Fintype.card α-2*a) (4-(a+b)) := Nat.le_of_lt_succ z.2.isLt
  have hpα : p ≤ Fintype.card α := by dsimp [p]; omega
  have hp4 : p ≤ 4 := by dsimp [p]; omega
  have hap : a ≤ min p (Fintype.card α-p) := by dsimp [p]; omega
  have hbp : b ≤ min (4-p) (Fintype.card β-(4-p)) := by dsimp [p]; omega
  let pp : Fin (min (Fintype.card α) 4+1) := ⟨p,Nat.lt_succ_of_le (le_min hpα hp4)⟩
  let qi : LevelLabels α p := ⟨⟨a,Nat.lt_succ_of_le hap⟩,z.1.2.1⟩
  let ci : LevelLabels β (4-p) := ⟨⟨b,Nat.lt_succ_of_le hbp⟩,z.1.2.2⟩
  exact ⟨pp,qi,ci⟩

lemma split_bounds (s v p a b : ℕ) (hs : s ≤ 4) (hv : 8 ≤ v)
    (hp : p ≤ min s 4) (ha : a ≤ min p (s-p)) (hb : b ≤ min (4-p) (v-(4-p))) :
    2*a ≤ s ∧ a+b ≤ 4 ∧ p-a ≤ min (s-2*a) (4-(a+b)) ∧ a < 3 ∧ b < 5 := by omega

noncomputable def splitToChain (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) : SplitLabels α β → ChainLabels α β := by
  rintro ⟨⟨p,hp⟩,⟨⟨a,ha⟩,i⟩,⟨⟨b,hb⟩,j⟩⟩
  have bounds := split_bounds (Fintype.card α) (Fintype.card β) p a b hα hβ
    (Nat.le_of_lt_succ hp) (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
  let ab : {ab : Fin 3 × Fin 5 // 2*ab.1.val ≤ Fintype.card α ∧ ab.1.val+ab.2.val ≤ 4} :=
    ⟨(⟨a,bounds.2.2.2.1⟩,⟨b,bounds.2.2.2.2⟩),bounds.1,bounds.2.1⟩
  let w : Blocks α β := ⟨ab,i,j⟩
  let t : Fin (min (Fintype.card α-2*a) (4-(a+b))+1) :=
    ⟨p-a,Nat.lt_succ_of_le bounds.2.2.1⟩
  exact ⟨w,t⟩

def chainKey (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (z : ChainLabels α β) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (blockA α β z.1,blockB α β z.1,z.1.2.1.val,z.1.2.2.val,z.2.val)

def splitKey (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (z : SplitLabels α β) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (z.1.val,z.2.1.1.val,z.2.2.1.val,z.2.1.2.val,z.2.2.2.val)

lemma chainKey_injective (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Function.Injective (chainKey α β) := by
  rintro ⟨⟨⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,h2a,hab⟩,⟨i,hi⟩,⟨j,hj⟩⟩,⟨t,ht⟩⟩
    ⟨⟨⟨⟨⟨a',ha'⟩,⟨b',hb'⟩⟩,h2a',hab'⟩,⟨i',hi'⟩,⟨j',hj'⟩⟩,⟨t',ht'⟩⟩ h
  change (a,b,i,j,t)=(a',b',i',j',t') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl

lemma splitKey_injective (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Function.Injective (splitKey α β) := by
  rintro ⟨⟨p,hp⟩,⟨⟨a,ha⟩,⟨i,hi⟩⟩,⟨⟨b,hb⟩,⟨j,hj⟩⟩⟩
    ⟨⟨p',hp'⟩,⟨⟨a',ha'⟩,⟨i',hi'⟩⟩,⟨⟨b',hb'⟩,⟨j',hj'⟩⟩⟩ h
  change (p,a,b,i,j)=(p',a',b',i',j') at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl

noncomputable def chainEquiv (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) : ChainLabels α β ≃ SplitLabels α β where
  toFun := chainToSplit α β hα hβ
  invFun := splitToChain α β hα hβ
  left_inv := by
    intro z
    apply chainKey_injective α β
    change (blockA α β z.1,blockB α β z.1,z.1.2.1.val,z.1.2.2.val,
      blockA α β z.1+z.2.val-blockA α β z.1)=_
    simp only [Nat.add_sub_cancel_left]
    rfl
  right_inv := by
    intro z
    have ha : z.2.1.1.val ≤ z.1.val := by
      have h := z.2.1.1.isLt
      have hm := min_le_left z.1.val (Fintype.card α-z.1.val)
      omega
    apply splitKey_injective α β
    change (z.2.1.1.val+(z.1.val-z.2.1.1.val),z.2.1.1.val,z.2.2.1.val,z.2.1.2.val,z.2.2.2.val)=_
    rw [Nat.add_sub_of_le ha]
    rfl


def reindexFunctions {ι κ : Type} (e : ι ≃ κ) : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun f := fun i => f (e i)
  invFun f := fun j => f (e.symm j)
  left_inv f := by funext j; simp
  right_inv f := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def curryFunctions {ι : Type} {κ : ι → Type} : (Sigma κ → ℝ) ≃ₗ[ℝ] (∀ i, κ i → ℝ) where
  toFun f := fun i j => f ⟨i,j⟩
  invFun f := fun x => f x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def chainCoordinates (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) :
    (lev (α ⊕ β) 4 → ℝ) ≃ₗ[ℝ]
      (∀ z : Blocks α β, Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1) → ℝ) :=
  (rawRepr α β hβ).trans ((reindexFunctions (chainEquiv α β hα hβ)).trans curryFunctions)

/-- Exact energy preservation on the complete subset space after grouping. -/
theorem chainCoordinates_energy (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (x : lev (α ⊕ β) 4 → ℝ) :
    (∑ z, energy (chainCoordinates α β hα hβ x z))=energy x := by
  change (∑ z, ∑ t, (rawRepr α β hβ x (chainEquiv α β hα hβ ⟨z,t⟩))^2)=energy x
  calc
    _ = ∑ y : ChainLabels α β, (rawRepr α β hβ x (chainEquiv α β hα hβ y))^2 :=
      (Fintype.sum_sigma _).symm
    _ = ∑ y : SplitLabels α β, (rawRepr α β hβ x y)^2 :=
      Equiv.sum_comp (chainEquiv α β hα hβ) (fun y => (rawRepr α β hβ x y)^2)
    _ = energy x := actualBasis_energy α β (by omega) x

/-- Every actual matrix acts by its full cross-Gram matrix in chain coordinates. -/
theorem chainCoordinates_matrix_action (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β)
    (A : Matrix (lev (α ⊕ β) 4) (lev (α ⊕ β) 4) ℝ) (x : lev (α ⊕ β) 4 → ℝ)
    (z : Blocks α β) (t : Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1)) :
    chainCoordinates α β hα hβ (A*ᵥx) z t=
      ∑ w : Blocks α β, ∑ u,
        matrixInSplitBasis α β (by omega) A (chainEquiv α β hα hβ ⟨z,t⟩)
          (chainEquiv α β hα hβ ⟨w,u⟩)*chainCoordinates α β hα hβ x w u := by
  change rawRepr α β hβ (A*ᵥx) (chainEquiv α β hα hβ ⟨z,t⟩)=_
  rw [rawRepr_matrix_action]
  change (∑ i : SplitLabels α β, matrixInSplitBasis α β (by omega) A
    (chainEquiv α β hα hβ ⟨z,t⟩) i*rawRepr α β hβ x i)=_
  rw [← Equiv.sum_comp (chainEquiv α β hα hβ)]
  exact Fintype.sum_sigma _

/-- The queried parity action is exact after the complete chain reindexing. -/
theorem chainCoordinates_parity (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hα : Fintype.card α ≤ 4) (hβ : 8 ≤ Fintype.card β) (x : lev (α ⊕ β) 4 → ℝ)
    (z : Blocks α β) (t : Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1)) :
    chainCoordinates α β hα hβ (signApply leftParity x) z t=
      (-1:ℝ)^(blockA α β z+t.val)*chainCoordinates α β hα hβ x z t := by
  change rawRepr α β hβ (signApply leftParity x) (chainEquiv α β hα hβ ⟨z,t⟩)=_
  rw [rawRepr_parity_action]
  rfl

end FiniteJohnson.Occupancy
