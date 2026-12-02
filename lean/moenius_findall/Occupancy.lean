import LadderBasis

/-! Exact subset splitting and the three nonzero occupancy blocks. -/

open scoped Matrix
namespace FiniteJohnson.Occupancy
open GroverParallel PairGram PrimitiveLifting

def levelEquiv {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (r : ℕ) :
    lev α r ≃ lev β r where
  toFun S := ⟨S.1.map e.toEmbedding,by simpa using S.2⟩
  invFun S := ⟨S.1.map e.symm.toEmbedding,by simpa using S.2⟩
  left_inv S := by apply Subtype.ext; simp [Finset.map_map]
  right_inv S := by apply Subtype.ext; simp [Finset.map_map]

def join4 {α β : Type} [DecidableEq α] [DecidableEq β] {p q : ℕ}
    (hpq : p+q=4) (S : lev α p) (T : lev β q) : lev (α ⊕ β) 4 :=
  ⟨S.1.disjSum T.1,by simpa [Finset.card_disjSum,S.2,T.2] using hpq⟩

lemma disjSum_inter {α β : Type} [DecidableEq α] [DecidableEq β]
    (S U : Finset α) (T V : Finset β) :
    (S.disjSum T) ∩ (U.disjSum V)=(S ∩ U).disjSum (T ∩ V) := by
  ext x
  cases x <;> simp

lemma inter_card_eq_iff_subset {α : Type} [DecidableEq α] (S T : Finset α) :
    (S ∩ T).card=S.card ↔ S ⊆ T := by
  constructor
  · intro h
    have he : S ∩ T=S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← he]
    exact Finset.inter_subset_right
  · intro h
    rw [Finset.inter_eq_left.mpr h]

lemma equal_card_inter_lt {α : Type} [DecidableEq α] {r : ℕ}
    (S T : lev α r) (hne : S ≠ T) : (S.1 ∩ T.1).card < r := by
  have hle : (S.1 ∩ T.1).card ≤ r := by
    simpa only [S.2] using Finset.card_le_card (Finset.inter_subset_left : S.1 ∩ T.1 ⊆ S.1)
  have he : (S.1 ∩ T.1).card ≠ r := by
    intro h
    have hs : S.1 ⊆ T.1 := (inter_card_eq_iff_subset S.1 T.1).mp (by simpa only [S.2] using h)
    apply hne
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hs (by rw [S.2,T.2])
  omega

lemma joined_inter_card {α β : Type} [DecidableEq α] [DecidableEq β]
    {p q r u : ℕ} (hpq : p+q=4) (hru : r+u=4)
    (S : lev α p) (T : lev β q) (U : lev α r) (V : lev β u) :
    ((join4 hpq S T).1 ∩ (join4 hru U V).1).card=(S.1 ∩ U.1).card+(T.1 ∩ V.1).card := by
  simp only [join4,disjSum_inter,Finset.card_disjSum]

theorem johnson_same_level {α β : Type} [DecidableEq α] [DecidableEq β]
    {p q : ℕ} (hpq : p+q=4) (S U : lev α p) (T V : lev β q) :
    johnson (α ⊕ β) 4 (join4 hpq S T) (join4 hpq U V)=
      johnson α p S U*(if T=V then 1 else 0)+
        (if S=U then 1 else 0)*johnson β q T V := by
  simp only [johnson_apply,joined_inter_card]
  by_cases hS : S=U
  · subst U
    by_cases hT : T=V
    · subst V
      have h₀ : ¬p+q+1=4 := by omega
      simp [h₀,S.2,T.2]
    · have hlt := equal_card_inter_lt T V hT
      have he : p+(T.1 ∩ V.1).card+1=4 ↔ (T.1 ∩ V.1).card+1=q := by omega
      simp [S.2,hT,he]
  · by_cases hT : T=V
    · subst V
      have hlt := equal_card_inter_lt S U hS
      have he : (S.1 ∩ U.1).card+q+1=4 ↔ (S.1 ∩ U.1).card+1=p := by omega
      simp [T.2,hS,he]
    · have h₁ := equal_card_inter_lt S U hS
      have h₂ := equal_card_inter_lt T V hT
      have h₀ : ¬(S.1 ∩ U.1).card+(T.1 ∩ V.1).card+1=4 := by omega
      simp [hS,hT,h₀]

theorem johnson_adjacent_level {α β : Type} [DecidableEq α] [DecidableEq β]
    {p q : ℕ} (hpq : p+q+1=4) (S : lev α (p+1)) (T : lev β q)
    (U : lev α p) (V : lev β (q+1)) :
    johnson (α ⊕ β) 4 (join4 (by omega) S T) (join4 (by omega) U V)=
      up α p S U*up β q V T := by
  simp only [johnson_apply,joined_inter_card,up_apply]
  have h₁ : (S.1 ∩ U.1).card ≤ p := by
    simpa only [U.2] using Finset.card_le_card (Finset.inter_subset_right : S.1 ∩ U.1 ⊆ U.1)
  have h₂ : (T.1 ∩ V.1).card ≤ q := by
    simpa only [T.2] using Finset.card_le_card (Finset.inter_subset_left : T.1 ∩ V.1 ⊆ T.1)
  have he₁ : (S.1 ∩ U.1).card=p ↔ U.1 ⊆ S.1 := by
    rw [Finset.inter_comm]
    simpa only [U.2] using inter_card_eq_iff_subset U.1 S.1
  have he₂ : (T.1 ∩ V.1).card=q ↔ T.1 ⊆ V.1 := by
    simpa only [T.2] using inter_card_eq_iff_subset T.1 V.1
  have hc : (S.1 ∩ U.1).card+(T.1 ∩ V.1).card+1=4 ↔ U.1 ⊆ S.1 ∧ T.1 ⊆ V.1 := by
    rw [← he₁,← he₂]
    omega
  by_cases hS : U.1 ⊆ S.1 <;> by_cases hT : T.1 ⊆ V.1 <;> simp [hc,hS,hT]

theorem johnson_nonadjacent_level {α β : Type} [DecidableEq α] [DecidableEq β]
    {p q r u : ℕ} (hpq : p+q=4) (hru : r+u=4) (hfar : p+1 < r ∨ r+1 < p)
    (S : lev α p) (T : lev β q) (U : lev α r) (V : lev β u) :
    johnson (α ⊕ β) 4 (join4 hpq S T) (join4 hru U V)=0 := by
  simp only [johnson_apply,joined_inter_card]
  have h₁ : (S.1 ∩ U.1).card ≤ p := by simpa only [S.2] using Finset.card_le_card (Finset.inter_subset_left : S.1 ∩ U.1 ⊆ S.1)
  have h₂ : (S.1 ∩ U.1).card ≤ r := by simpa only [U.2] using Finset.card_le_card (Finset.inter_subset_right : S.1 ∩ U.1 ⊆ U.1)
  have h₃ : (T.1 ∩ V.1).card ≤ q := by simpa only [T.2] using Finset.card_le_card (Finset.inter_subset_left : T.1 ∩ V.1 ⊆ T.1)
  have h₄ : (T.1 ∩ V.1).card ≤ u := by simpa only [V.2] using Finset.card_le_card (Finset.inter_subset_right : T.1 ∩ V.1 ⊆ V.1)
  have h₀ : ¬(S.1 ∩ U.1).card+(T.1 ∩ V.1).card+1=4 := by omega
  simp [h₀]

abbrev SplitLevel (α β : Type) [Fintype α] (r : ℕ) :=
  Σ p : Fin (min (Fintype.card α) r+1), lev α p.val × lev β (r-p.val)

def joinSplit {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (r : ℕ)
    (z : SplitLevel α β r) : lev (α ⊕ β) r :=
  ⟨z.2.1.1.disjSum z.2.2.1,by
    rw [Finset.card_disjSum,z.2.1.2,z.2.2.2]
    have hp := z.1.isLt
    have hm := min_le_right (Fintype.card α) r
    omega⟩

theorem joinSplit_bijective {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    Function.Bijective (joinSplit (α := α) (β := β) r) := by
  constructor
  · rintro ⟨p,S,T⟩ ⟨q,U,V⟩ h
    have hv := congrArg Subtype.val h
    have he := Finset.disjSum_inj.mp hv
    have hpq : p=q := by apply Fin.ext; have := congrArg Finset.card he.1; rw [S.2,U.2] at this; exact this
    subst q
    have hS : S=U := Subtype.ext he.1
    have hT : T=V := Subtype.ext he.2
    subst U
    subst V
    rfl
  · intro S
    have hcard : S.1.toLeft.card+S.1.toRight.card=S.1.card := Finset.card_toLeft_add_card_toRight
    rw [S.2] at hcard
    have hleft : S.1.toLeft.card ≤ min (Fintype.card α) r := by
      apply le_min
      · exact Finset.card_le_univ _
      · omega
    have hright : S.1.toRight.card=r-S.1.toLeft.card := by omega
    refine ⟨⟨⟨S.1.toLeft.card,by omega⟩,⟨S.1.toLeft,rfl⟩,⟨S.1.toRight,hright⟩⟩,?_⟩
    apply Subtype.ext
    exact Finset.toLeft_disjSum_toRight

noncomputable def splitEquiv (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    lev (α ⊕ β) r ≃ SplitLevel α β r :=
  (Equiv.ofBijective (joinSplit r) (joinSplit_bijective r)).symm

@[simp] theorem splitEquiv_join (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β]
    (r : ℕ) (z : SplitLevel α β r) : splitEquiv α β r (joinSplit r z)=z :=
  (Equiv.ofBijective (joinSplit r) (joinSplit_bijective r)).symm_apply_apply z

end FiniteJohnson.Occupancy
