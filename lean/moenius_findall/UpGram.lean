import CompressedJohnson

/-! Scalar cross-Gram blocks in the complete primitive labels. -/

open scoped Matrix
namespace FiniteJohnson.PrimitiveLifting
open GroverParallel PairGram

abbrev PrimitiveTag (α : Type) [Fintype α] [DecidableEq α] :=
  Σ a : ℕ, Fin (Module.finrank ℝ (primitiveSpace α a))

def levelTag (α : Type) [Fintype α] [DecidableEq α] (p : ℕ) (i : LevelLabels α p) : PrimitiveTag α :=
  ⟨i.1.val,i.2⟩

noncomputable def upEdge (N p a : ℕ) : ℝ :=
  Real.sqrt ((((p-a:ℕ):ℝ)+1)*((N:ℝ)-2*a-((p-a:ℕ):ℝ)))

set_option backward.isDefEq.respectTransparency false in
theorem complete_up_gram (α : Type) [Fintype α] [DecidableEq α]
    (p : ℕ) (hp : p+1 ≤ Fintype.card α) (i : LevelLabels α (p+1)) (j : LevelLabels α p) :
    (fun S => labelVector α (p+1) i S) ⬝ᵥ(up α p*ᵥ(fun T => labelVector α p j T))=
      upEdge (Fintype.card α) p j.1.val*(if levelTag α (p+1) i=levelTag α p j then 1 else 0) := by
  classical
  rcases i with ⟨⟨a,ha⟩,i⟩
  rcases j with ⟨⟨b,hb⟩,j⟩
  have ha' : a ≤ min (p+1) (Fintype.card α-(p+1)) := Nat.le_of_lt_succ ha
  have hb' : b ≤ min p (Fintype.card α-p) := Nat.le_of_lt_succ hb
  have hap : a ≤ p+1 := (le_min_iff.mp ha').1
  have hbp : b ≤ p := (le_min_iff.mp hb').1
  change levelVector α (p+1) a hap i ⬝ᵥ(up α p*ᵥlevelVector α p b hbp j)=
    upEdge (Fintype.card α) p b*(if (⟨a,i⟩ : PrimitiveTag α)=⟨b,j⟩ then 1 else 0)
  by_cases hab : a=b
  · subst b
    have hN : a+p+1 ≤ Fintype.card α := by omega
    rw [levelVector_up_inner_same α p a hbp hN]
    simp [upEdge]
  · have haN : 2*a ≤ Fintype.card α := by omega
    have hbN : 2*b ≤ Fintype.card α := by omega
    rw [levelVector_up_inner_distinct α p a b hap hbp haN hbN hab]
    simp [hab]

end FiniteJohnson.PrimitiveLifting
