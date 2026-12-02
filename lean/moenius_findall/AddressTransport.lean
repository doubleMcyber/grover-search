import Occupancy
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Exact address relabeling for the Johnson polynomial and its parity form. -/

open scoped Matrix Polynomial
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram GeneralRepresentation Polynomial

lemma mapped_inter {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (S T : Finset α) :
    S.map e.toEmbedding ∩ T.map e.toEmbedding=(S ∩ T).map e.toEmbedding := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨s,hs,hse⟩,⟨t,ht,hte⟩⟩
    have hst : s=t := e.injective (hse.trans hte.symm)
    subst t
    exact ⟨s,⟨hs,ht⟩,hse⟩
  · rintro ⟨s,⟨hs,ht⟩,hse⟩
    exact ⟨⟨s,hs,hse⟩,⟨s,ht,hse⟩⟩

theorem johnson_address_relabel {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (r : ℕ) (S T : lev α r) :
    johnson β r (levelEquiv e r S) (levelEquiv e r T)=johnson α r S T := by
  simp only [johnson_apply]
  change (if ((S.1.map e.toEmbedding) ∩ (T.1.map e.toEmbedding)).card+1=r then (1:ℝ) else 0)=_
  rw [mapped_inter,Finset.card_map]

theorem polynomial_address_relabel {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (r : ℕ) (q : ℝ[X]) (S T : lev α r) :
    aeval (johnson β r) q (levelEquiv e r S) (levelEquiv e r T)=aeval (johnson α r) q S T := by
  let E := Matrix.reindexAlgEquiv ℝ ℝ (levelEquiv e r).symm
  have hJ : E (johnson β r)=johnson α r := by
    ext U V
    exact johnson_address_relabel e r U V
  have h := Polynomial.aeval_algHom_apply E (johnson β r) q
  rw [hJ] at h
  exact congrArg (fun A : Matrix (lev α r) (lev α r) ℝ => A S T) h.symm

/-- Removing the diagonal has no effect on a signed parity difference. -/
theorem parity_diagonal_cancel {ι : Type} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (σ : ι → ℝ) (hσ : ∀ i, σ i*σ i=1) (i j : ι) :
    (P-Matrix.diagonal (fun k => P k k)) i j-
      σ i*(P-Matrix.diagonal (fun k => P k k)) i j*σ j=P i j-σ i*P i j*σ j := by
  by_cases h : i=j
  · subst j
    simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq,sub_self,mul_zero,zero_mul]
    calc
      0 = P i i-(σ i*σ i)*P i i := by rw [hσ]; ring
      _ = _ := by ring
  · simp only [Matrix.sub_apply,Matrix.diagonal_apply_ne _ h,sub_zero]

theorem gap_parity_eq_polynomial {α : Type} [Fintype α] [DecidableEq α]
    (r : ℕ) (c : ℕ → ℝ) (d : lev α (r+1) → ℕ) (S T : lev α (r+1)) :
    gapPotential α r c S T-(-1:ℝ)^(d S)*gapPotential α r c S T*(-1:ℝ)^(d T)=
      aeval (johnson α (r+1)) (gapPoly (Fintype.card α) r c) S T-
        (-1:ℝ)^(d S)*aeval (johnson α (r+1)) (gapPoly (Fintype.card α) r c) S T*(-1:ℝ)^(d T) := by
  apply parity_diagonal_cancel
  intro i
  rcases neg_one_pow_eq_or ℝ (d i) with h | h <;> rw [h] <;> norm_num

abbrev QueryAddress (N : ℕ) (B : Finset (Fin N)) := {i : Fin N // i ∈ B}
abbrev OtherAddress (N : ℕ) (B : Finset (Fin N)) := {i : Fin N // i ∉ B}

def addressEquiv {N : ℕ} (B : Finset (Fin N)) : QueryAddress N B ⊕ OtherAddress N B ≃ Fin N :=
  Equiv.sumCompl (fun i => i ∈ B)

theorem address_query_image {N : ℕ} (B : Finset (Fin N))
    (S : Finset (QueryAddress N B ⊕ OtherAddress N B)) :
    S.map (addressEquiv B).toEmbedding ∩ B=
      S.toLeft.map (Function.Embedding.subtype (fun i : Fin N => i ∈ B)) := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_map,Equiv.coe_toEmbedding,Finset.mem_toLeft]
  constructor
  · rintro ⟨⟨y,hy,hx⟩,hB⟩
    cases y with
    | inl y => exact ⟨y,hy,hx⟩
    | inr y =>
      change y.val=x at hx
      subst x
      exact (y.property hB).elim
  · rintro ⟨y,hy,hx⟩
    refine ⟨⟨Sum.inl y,hy,hx⟩,?_⟩
    change y.val=x at hx
    rw [← hx]
    exact y.property

theorem address_query_count {N : ℕ} (B : Finset (Fin N))
    (S : lev (QueryAddress N B ⊕ OtherAddress N B) 4) :
    (((levelEquiv (addressEquiv B) 4 S).1 ∩ B).card)=S.1.toLeft.card := by
  change (S.1.map (addressEquiv B).toEmbedding ∩ B).card=_
  rw [address_query_image,Finset.card_map]

theorem address_dimensions {N : ℕ} (B : Finset (Fin N)) :
    Fintype.card (QueryAddress N B)=B.card ∧ Fintype.card (OtherAddress N B)=N-B.card := by
  have hq : Fintype.card (QueryAddress N B)=B.card := Fintype.card_coe B
  have htotal : Fintype.card (QueryAddress N B)+Fintype.card (OtherAddress N B)=N := by
    rw [← Fintype.card_sum]
    simpa only [Fintype.card_fin] using Fintype.card_congr (addressEquiv B)
  omega

theorem qform_address_relabel {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℝ) (x : κ → ℝ) :
    qform (fun i j => A (e i) (e j)) (fun i => x (e i))=qform A x := by
  unfold qform
  simp_rw [← Equiv.sum_comp e (fun j => A _ j*x _*x j)]
  exact Equiv.sum_comp e (fun i => ∑ j, A i (e j)*x i*x (e j))

end FiniteJohnson.Occupancy
