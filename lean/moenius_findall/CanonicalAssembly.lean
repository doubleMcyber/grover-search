import ChainRealization
import ConditionalFour

/-! The full specification bridge reduced to one explicit finite Johnson action. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting GeneralRepresentation FourBlocks JointFindAllCore

noncomputable def castBlockCoordinates {ι κ : Type} (s t : ℕ) (hst : s=t) (a b : κ → ℕ)
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ z, Fin (blockLength s 3 (a z) (b z)+1) → ℝ)) :
    (ι → ℝ) ≃ₗ[ℝ] (∀ z, Fin (blockLength t 3 (a z) (b z)+1) → ℝ) := by
  subst t
  exact C

lemma castBlockCoordinates_energy {ι κ : Type} [Fintype ι] [Fintype κ]
    (s t : ℕ) (hst : s=t) (a b : κ → ℕ)
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ z, Fin (blockLength s 3 (a z) (b z)+1) → ℝ))
    (hC : ∀ x, (∑ z, energy (C x z))=energy x) :
    ∀ x, (∑ z, energy (castBlockCoordinates s t hst a b C x z))=energy x := by
  subst t
  exact hC

lemma castBlockCoordinates_qform {ι κ : Type} [Fintype κ]
    (s t : ℕ) (hst : s=t) (a b : κ → ℕ)
    (C : (ι → ℝ) ≃ₗ[ℝ] (∀ z, Fin (blockLength s 3 (a z) (b z)+1) → ℝ))
    (c : ℕ → ℝ) (u : ℝ) (x : ι → ℝ) :
    (∑ z, qform (parityBlock t (a z) (b z) c u) (castBlockCoordinates s t hst a b C x z))=
      ∑ z, qform (parityBlock s (a z) (b z) c u) (C x z) := by
  subst t
  rfl

lemma gap_parity_address_relabel {N : ℕ} (B : Finset (Fin N)) (c : ℕ → ℝ)
    (S T : lev (QueryAddress N B ⊕ OtherAddress N B) 4) :
    gapPotential (Fin N) 3 c (levelEquiv (addressEquiv B) 4 S) (levelEquiv (addressEquiv B) 4 T)-
      (-1:ℝ)^(((levelEquiv (addressEquiv B) 4 S).1 ∩ B).card)*
      gapPotential (Fin N) 3 c (levelEquiv (addressEquiv B) 4 S) (levelEquiv (addressEquiv B) 4 T)*
      (-1:ℝ)^(((levelEquiv (addressEquiv B) 4 T).1 ∩ B).card)=
    gapPotential (QueryAddress N B ⊕ OtherAddress N B) 3 c S T-
      leftParity S*gapPotential (QueryAddress N B ⊕ OtherAddress N B) 3 c S T*leftParity T := by
  have hcard : Fintype.card (QueryAddress N B ⊕ OtherAddress N B)=N := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (addressEquiv B)
  rw [gap_parity_eq_polynomial 3 c (fun U => (U.1 ∩ B).card)]
  change _=gapPotential _ 3 c S T-(-1:ℝ)^S.1.toLeft.card*gapPotential _ 3 c S T*(-1:ℝ)^T.1.toLeft.card
  rw [gap_parity_eq_polynomial 3 c (fun U => U.1.toLeft.card)]
  simp only [Fintype.card_fin,hcard,address_query_count]
  rw [polynomial_address_relabel (addressEquiv B) 4]

theorem canonical_of_grouped_johnson (hJ : GroupedJohnsonAction44) : CanonicalRepresentation44 := by
  classical
  refine ⟨0,?_⟩
  intro N hN B hB
  let α := QueryAddress N B
  let β := OtherAddress N B
  have hαcard : Fintype.card α=B.card := (address_dimensions B).1
  have hβcard : Fintype.card β=N-B.card := (address_dimensions B).2
  have hα : Fintype.card α ≤ 4 := hαcard.trans_le hB
  have hβ : 8 ≤ Fintype.card β := by omega
  let I := Blocks α β
  let M := Fintype.card I
  let enum : I ≃ Fin M := Fintype.equivFin I
  let a : Fin M → ℕ := fun j => blockA α β (enum.symm j)
  let b : Fin M → ℕ := fun j => blockB α β (enum.symm j)
  let E : lev (α ⊕ β) 4 ≃ lev (Fin N) 4 := levelEquiv (addressEquiv B) 4
  let C0 : (lev (Fin N) 4 → ℝ) ≃ₗ[ℝ]
      (∀ j : Fin M, Fin (blockLength (Fintype.card α) 3 (a j) (b j)+1) → ℝ) :=
    (reindexFunctions E).trans ((chainCoordinates α β hα hβ).trans
      (LinearEquiv.piCongrLeft' ℝ
        (fun z : I => Fin (blockLength (Fintype.card α) 3 (blockA α β z) (blockB α β z)+1) → ℝ) enum))
  have henergy : ∀ x, (∑ j, energy (C0 x j))=energy x := by
    intro x
    change (∑ j, energy (chainCoordinates α β hα hβ (fun S => x (E S)) (enum.symm j)))=energy x
    calc
      _ = ∑ z : I, energy (chainCoordinates α β hα hβ (fun S => x (E S)) z) :=
        Equiv.sum_comp enum.symm (fun z : I => energy (chainCoordinates α β hα hβ (fun S => x (E S)) z))
      _ = energy (fun S => x (E S)) := chainCoordinates_energy α β hα hβ (fun S => x (E S))
      _ = energy x := Equiv.sum_comp E (fun S => (x S)^2)
  have hreal : ∀ x,
      qform (fun S T => gapPotential (Fin N) 3 c44 S T-
        (-1:ℝ)^((S.1 ∩ B).card)*gapPotential (Fin N) 3 c44 S T*(-1:ℝ)^((T.1 ∩ B).card)) x=
      ∑ j, qform (parityBlock (Fintype.card α) (a j) (b j) c44 (1/(N:ℝ))) (C0 x j) := by
    intro x
    have htotal : Fintype.card α+Fintype.card β=N := by
      simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr (addressEquiv B)
    let K := fun S T : lev (Fin N) 4 => gapPotential (Fin N) 3 c44 S T-
      (-1:ℝ)^((S.1 ∩ B).card)*gapPotential (Fin N) 3 c44 S T*(-1:ℝ)^((T.1 ∩ B).card)
    calc
      _ = qform (fun S T => K (E S) (E T)) (fun S => x (E S)) := (qform_address_relabel E K x).symm
      _ = qform (fun S T => gapPotential (α ⊕ β) 3 c44 S T-
          leftParity S*gapPotential (α ⊕ β) 3 c44 S T*leftParity T) (fun S => x (E S)) := by
        apply congrArg (fun A => qform A (fun S => x (E S)))
        funext S T
        exact gap_parity_address_relabel B c44 S T
      _ = ∑ z : I, qform (parityBlock (Fintype.card α) (blockA α β z) (blockB α β z) c44
          (1/(N:ℝ))) (chainCoordinates α β hα hβ (fun S => x (E S)) z) := by
        simpa only [htotal] using chain_gap_parity_of_johnson_action α β hα hβ (hJ α β hα hβ) c44 (fun S => x (E S))
      _ = _ := (Equiv.sum_comp enum.symm (fun z : I =>
        qform (parityBlock (Fintype.card α) (blockA α β z) (blockB α β z) c44 (1/(N:ℝ)))
          (chainCoordinates α β hα hβ (fun S => x (E S)) z))).symm
  refine ⟨M,⟨{
    a := a
    b := b
    h2a := ?_
    hab := ?_
    coordinates := castBlockCoordinates (Fintype.card α) B.card hαcard a b C0
    orthogonal := castBlockCoordinates_energy _ _ hαcard a b C0 henergy
    realization := ?_
  }⟩⟩
  · intro j
    rw [← hαcard]
    exact (enum.symm j).1.2.1
  · intro j
    exact (enum.symm j).1.2.2
  · intro x
    calc
      _ = ∑ j, qform (parityBlock (Fintype.card α) (a j) (b j) c44 (1/(N:ℝ))) (C0 x j) := hreal x
      _ = _ := (castBlockCoordinates_qform _ _ hαcard a b C0 c44 (1/(N:ℝ)) x).symm

theorem remaining_of_grouped_johnson (hJ : GroupedJohnsonAction44) : RemainingTask44 :=
  canonical_representation_implies_remaining (canonical_of_grouped_johnson hJ)

end FiniteJohnson.Occupancy
