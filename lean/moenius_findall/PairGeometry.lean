import PairGram
import GeneralizedPotential
import Mathlib

/-! Pair incidence and the complete one-point/two-point subset splitting. -/
open scoped Matrix
namespace FiniteJohnson.PairGeometry
open GroverParallel PairGram

lemma card_rest {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card (Rest x)+1 = Fintype.card α := by
  rw [Fintype.card_of_subtype (p := fun a : α => a ≠ x) (Finset.univ.erase x) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ]
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

noncomputable def splitPoint {α : Type*} [DecidableEq α] (x : α) (k : ℕ) :
    lev (Rest x) k ⊕ lev (Rest x) (k+1) ≃ lev α (k+1) :=
  Equiv.ofBijective (Sum.elim (eIn x) (eOut x))
    ⟨by
      rintro (T|U) (T'|U') h
      · exact congrArg Sum.inl (eIn_injective x k h)
      · exact (eIn_ne_eOut x T U' h).elim
      · exact (eIn_ne_eOut x T' U h.symm).elim
      · exact congrArg Sum.inr (eOut_injective x k h),
    by
      intro S
      rcases eIn_or_eOut x S with ⟨T,h⟩|⟨U,h⟩
      · exact ⟨Sum.inl T,h⟩
      · exact ⟨Sum.inr U,h⟩⟩

lemma not_mem_map {α : Type*} [DecidableEq α] (x : α) (T : Finset (Rest x)) :
    x ∉ T.map (Function.Embedding.subtype (· ≠ x)) := by
  intro h
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp h
  exact a.2 ha

lemma inter_in_in {α : Type*} [DecidableEq α] (x : α) {k l : ℕ}
    (T : lev (Rest x) k) (U : lev (Rest x) l) :
    ((eIn x T).1 ∩ (eIn x U).1).card = (T.1 ∩ U.1).card+1 := by
  have hx : x ∉ T.1.map (Function.Embedding.subtype (· ≠ x)) ∩
      U.1.map (Function.Embedding.subtype (· ≠ x)) :=
    fun h => not_mem_map x T.1 (Finset.mem_inter.mp h).1
  change (insert x (T.1.map _) ∩ insert x (U.1.map _)).card = _
  rw [← Finset.insert_inter_distrib,Finset.card_insert_of_notMem hx,
    ← Finset.map_inter,Finset.card_map]

lemma inter_in_out {α : Type*} [DecidableEq α] (x : α) {k l : ℕ}
    (T : lev (Rest x) k) (U : lev (Rest x) (l+1)) :
    ((eIn x T).1 ∩ (eOut x U).1).card = (T.1 ∩ U.1).card := by
  change (insert x (T.1.map _) ∩ U.1.map _).card = _
  rw [Finset.insert_inter_of_notMem (not_mem_map x U.1),← Finset.map_inter,Finset.card_map]

lemma inter_out_out {α : Type*} [DecidableEq α] (x : α) {k l : ℕ}
    (T : lev (Rest x) (k+1)) (U : lev (Rest x) (l+1)) :
    ((eOut x T).1 ∩ (eOut x U).1).card = (T.1 ∩ U.1).card := by
  change (T.1.map _ ∩ U.1.map _).card = _
  rw [← Finset.map_inter,Finset.card_map]

lemma zero_set {α : Type*} (Z : lev α 0) : Z.1 = ∅ := Finset.card_eq_zero.mp Z.2

lemma zero_card (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (lev α 0) = 1 := by
  rw [Fintype.card_finset_len]
  simp

lemma one_card (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (lev α 1) = Fintype.card α := by
  rw [Fintype.card_finset_len]
  simp

lemma inter_one {α : Type*} [DecidableEq α] (T : lev α 1) (U : lev α 2) :
    ((T.1 ∩ U.1).card : ℝ) = up α 1 U T := by
  have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := T.1) (s₂ := U.1))
  have hT := T.2
  rw [up_apply]
  split_ifs with h
  · rw [Finset.inter_eq_left.mpr h,hT]
    norm_num
  · have hh : (T.1 ∩ U.1).card = 0 := by
      by_contra hh
      have hc : (T.1 ∩ U.1).card = 1 := by omega
      have he : T.1 ∩ U.1 = T.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact h (Finset.inter_eq_left.mp he)
    rw [hh]
    norm_num

lemma up_zero (α : Type*) [DecidableEq α] : up α 0 = ones (lev α 1) (lev α 0) := by
  ext T Z
  simp [up_apply,zero_set Z,ones]

lemma incidence_gram (α : Type*) [Fintype α] [DecidableEq α] :
    (up α 1)ᵀ*up α 1 = ((Fintype.card α : ℝ)-2) • 1+ones (lev α 1) (lev α 1) := by
  have h := up_down_comm α 0
  have h0 : up α 0*(up α 0)ᵀ = ones (lev α 1) (lev α 1) := by
    rw [up_zero]
    ext i j
    simp [Matrix.mul_apply,ones,zero_card]
  norm_num at h
  rw [h0] at h
  exact sub_eq_iff_eq_add.mp h

lemma sum_lev_ite {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ)
    (P : Finset α → Prop) [DecidablePred P] :
    (∑ T : lev α r, if P T.1 then (1:ℝ) else 0) =
      (((Finset.univ : Finset (Finset α)).filter (fun T => T.card=r ∧ P T)).card : ℝ) := by
  have h := Finset.sum_subtype (p := fun T : Finset α => T.card=r) (F := inferInstance)
    ((Finset.univ : Finset (Finset α)).filter (fun T => T.card=r)) (by simp)
    (fun T => if P T then (1:ℝ) else 0)
  rw [← h,Finset.sum_boole,Finset.filter_filter]

lemma incidence_rowsum {α : Type*} [Fintype α] [DecidableEq α] (U : lev α 2) :
    ∑ T : lev α 1, up α 1 U T = 2 := by
  rw [show (∑ T : lev α 1,up α 1 U T) =
    ∑ T : lev α 1,if T.1 ⊆ U.1 then (1:ℝ) else 0 from rfl,
    sum_lev_ite 1 (fun T : Finset α => T ⊆ U.1)]
  have h : ((Finset.univ : Finset (Finset α)).filter (fun T => T.card=1 ∧ T ⊆ U.1)) =
      Finset.powersetCard 1 U.1 := by
    ext T
    simp [Finset.mem_powersetCard,and_comm]
  rw [h,Finset.card_powersetCard,U.2]
  norm_num

lemma incidence_colsum {α : Type*} [Fintype α] [DecidableEq α] (T : lev α 1) :
    ∑ U : lev α 2, up α 1 U T = (Fintype.card α : ℝ)-1 := by
  have h := congrFun (congrArg (fun A : Matrix (lev α 1) (lev α 1) ℝ =>
    A*ᵥ (1 : lev α 1 → ℝ)) (incidence_gram α)) T
  rw [← Matrix.mulVec_mulVec] at h
  have hr : up α 1*ᵥ(1 : lev α 1 → ℝ) = fun _ => 2 := by
    funext U
    simpa [Matrix.mulVec,dotProduct] using incidence_rowsum U
  rw [hr] at h
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] at h
  simp [Matrix.mulVec,dotProduct,ones,one_card,← Finset.sum_mul] at h
  linarith

noncomputable def pairKernel (α : Type*) [DecidableEq α] (t q : ℝ) :
    Matrix (lev α 2) (lev α 2) ℝ := fun S T => t*((S.1 ∩ T.1).card : ℝ)+q

noncomputable def pairPotential (α : Type*) [DecidableEq α] (t q : ℝ) :
    Matrix (lev α 2) (lev α 2) ℝ :=
  pairKernel α t q-Matrix.diagonal (fun S => pairKernel α t q S S)

lemma pairPotential_diag {α : Type*} [DecidableEq α] (t q : ℝ) (S : lev α 2) :
    pairPotential α t q S S = 0 := by simp [pairPotential]

lemma pairPotential_symm {α : Type*} [DecidableEq α] (t q : ℝ) (S T : lev α 2) :
    pairPotential α t q S T = pairPotential α t q T S := by
  by_cases h : S=T
  · subst T; rfl
  · simp [pairPotential,pairKernel,Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h),Finset.inter_comm]

lemma pairPotential_offdiag {α : Type*} [DecidableEq α] (t q : ℝ)
    {S T : lev α 2} (h : S ≠ T) :
    pairPotential α t q S T = pairKernel α t q S T := by
  simp [pairPotential,Matrix.diagonal_apply_ne _ h]

noncomputable def crossOne (α : Type*) [DecidableEq α] (t q : ℝ) :
    Matrix (lev α 2) (lev α 1) ℝ := fun U T => 2*(t*up α 1 U T+q)

noncomputable def gramA (v : ℕ) (t : ℝ) : ℝ := 4*t^2*((v:ℝ)-2)

noncomputable def gramB (v : ℕ) (t q : ℝ) : ℝ :=
  4*(t^2+2*t*q*((v:ℝ)-1)+q^2*(v.choose 2 : ℝ))

lemma crossOne_gram (α : Type*) [Fintype α] [DecidableEq α] (t q : ℝ) :
    (crossOne α t q)ᵀ*crossOne α t q =
      gramA (Fintype.card α) t • (1 : Matrix (lev α 1) (lev α 1) ℝ)+
      gramB (Fintype.card α) t q • ones (lev α 1) (lev α 1) := by
  ext S T
  have hst := congrFun (congrFun (incidence_gram α) S) T
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,ones] at hst
  change (∑ U : lev α 2, (2*(t*up α 1 U S+q))*(2*(t*up α 1 U T+q))) = _
  calc
    _ = 4*t^2*(∑ U : lev α 2, up α 1 U S*up α 1 U T)+
        4*t*q*(∑ U : lev α 2, up α 1 U S)+
        4*t*q*(∑ U : lev α 2, up α 1 U T)+
        4*q^2*(Fintype.card (lev α 2) : ℝ) := by
      calc
        _ = ∑ U : lev α 2, (4*t^2*(up α 1 U S*up α 1 U T)+
            4*t*q*up α 1 U S+4*t*q*up α 1 U T+4*q^2) := by
          apply Finset.sum_congr rfl
          intro U _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
          simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          ring
    _ = _ := by
      rw [hst,incidence_colsum,incidence_colsum,Fintype.card_finset_len]
      simp [gramA,gramB,Matrix.add_apply,Matrix.smul_apply,ones]
      <;> ring

def productSign {α : Type*} [DecidableEq α] (B : Finset α) : lev α 2 → ℝ :=
  fun S => ∏ x ∈ B, signD x S

lemma sign_in {α : Type*} [DecidableEq α] (x : α) {k : ℕ} (T : lev (Rest x) k) :
    signD x (eIn x T) = -1 := by simp [signD,eIn]

lemma sign_out {α : Type*} [DecidableEq α] (x : α) {k : ℕ} (T : lev (Rest x) (k+1)) :
    signD x (eOut x T) = 1 := by simp [signD,eOut,not_mem_map]

lemma sign_other_in {α : Type*} [DecidableEq α] (x : α) (y : Rest x)
    {k : ℕ} (T : lev (Rest x) k) : signD y.1 (eIn x T) = signD y T := by
  have h : (y.1 ∈ (eIn x T).1) ↔ y ∈ T.1 := by
    simp [eIn,Finset.mem_map,y.2,Ne.symm y.2,Subtype.ext_iff]
  simp only [signD,h]

lemma sign_other_out {α : Type*} [DecidableEq α] (x : α) (y : Rest x)
    {k : ℕ} (T : lev (Rest x) (k+1)) : signD y.1 (eOut x T) = signD y T := by
  have h : (y.1 ∈ (eOut x T).1) ↔ y ∈ T.1 := by
    simp [eOut,Finset.mem_map,Subtype.ext_iff,y.2]
  simp only [signD,h]

lemma single_HY (α : Type) [Fintype α] [DecidableEq α] (x : α) (t q : ℝ)
    (ha : gramA (Fintype.card (Rest x)) t ≤ 1)
    (hb : gramA (Fintype.card (Rest x)) t+
      (Fintype.card (Rest x) : ℝ)*gramB (Fintype.card (Rest x)) t q ≤ 1)
    {d : ℕ} : HY (d := d) (pairPotential α t q) (signD x) := by
  let e := (Equiv.sumComm _ _).trans (splitPoint x 1)
  apply bipartite_HY e _ _ (crossOne (Rest x) t q)
  · intro y
    simpa only [one_mul] using contraction_of_scalar_gram _ _ _ 1
      (crossOne_gram (Rest x) t q) ha (by simpa [one_card] using hb) y
  · intro U V
    change pairPotential α t q (eOut x U) (eOut x V)-
      signD x (eOut x U)*pairPotential α t q (eOut x U) (eOut x V)*signD x (eOut x V)=0
    rw [sign_out,sign_out]
    ring
  · intro U V
    change pairPotential α t q (eIn x U) (eIn x V)-
      signD x (eIn x U)*pairPotential α t q (eIn x U) (eIn x V)*signD x (eIn x V)=0
    rw [sign_in,sign_in]
    ring
  · intro U T
    change pairPotential α t q (eOut x U) (eIn x T)-
      signD x (eOut x U)*pairPotential α t q (eOut x U) (eIn x T)*signD x (eIn x T) = _
    rw [sign_out,sign_in,pairPotential_offdiag t q (eIn_ne_eOut x T U).symm]
    dsimp only [pairKernel,crossOne]
    rw [Finset.inter_comm,inter_in_out,inter_one]
    ring
  · intro U T
    change pairPotential α t q (eIn x T) (eOut x U)-
      signD x (eIn x T)*pairPotential α t q (eIn x T) (eOut x U)*signD x (eOut x U) = _
    rw [sign_out,sign_in,pairPotential_offdiag t q (eIn_ne_eOut x T U)]
    simp only [pairKernel,inter_in_out,inter_one,crossOne]
    ring

def fourSwap (a b c e : Type*) : (a ⊕ e) ⊕ (b ⊕ c) ≃ (a ⊕ b) ⊕ (c ⊕ e) where
  toFun
    | .inl (.inl z) => .inl (.inl z)
    | .inl (.inr p) => .inr (.inr p)
    | .inr (.inl u) => .inl (.inr u)
    | .inr (.inr v) => .inr (.inl v)
  invFun
    | .inl (.inl z) => .inl (.inl z)
    | .inl (.inr u) => .inr (.inl u)
    | .inr (.inl v) => .inr (.inr v)
    | .inr (.inr p) => .inl (.inr p)
  left_inv := by rintro ((z|p)|(u|v)) <;> rfl
  right_inv := by rintro ((z|u)|(v|p)) <;> rfl

noncomputable def splitTwo {α : Type*} [DecidableEq α] (x : α) (y : Rest x) :
    (lev (Rest y) 0 ⊕ lev (Rest y) 2) ⊕
      (lev (Rest y) 1 ⊕ lev (Rest y) 1) ≃ lev α 2 :=
  (fourSwap _ _ _ _).trans
    ((Equiv.sumCongr (splitPoint y 0) (splitPoint y 1)).trans (splitPoint x 1))

lemma splitTwo_even_sign {α : Type*} [DecidableEq α] (x : α) (y : Rest x)
    (s : lev (Rest y) 0 ⊕ lev (Rest y) 2) :
    signD x (splitTwo x y (.inl s))*signD y.1 (splitTwo x y (.inl s)) = 1 := by
  rcases s with z|p
  · change signD x (eIn x (eIn y z))*signD y.1 (eIn x (eIn y z))=1
    rw [sign_in,sign_other_in,sign_in]
    norm_num
  · change signD x (eOut x (eOut y p))*signD y.1 (eOut x (eOut y p))=1
    rw [sign_out,sign_other_out,sign_out]
    norm_num

lemma splitTwo_odd_sign {α : Type*} [DecidableEq α] (x : α) (y : Rest x)
    (s : lev (Rest y) 1 ⊕ lev (Rest y) 1) :
    signD x (splitTwo x y (.inr s))*signD y.1 (splitTwo x y (.inr s)) = -1 := by
  rcases s with u|v
  · change signD x (eIn x (eOut y u))*signD y.1 (eIn x (eOut y u))= -1
    rw [sign_in,sign_other_in,sign_out]
    norm_num
  · change signD x (eOut x (eIn y v))*signD y.1 (eOut x (eIn y v))= -1
    rw [sign_out,sign_other_out,sign_in]
    norm_num

lemma splitTwo_kernel {α : Type*} [DecidableEq α] (x : α) (y : Rest x) (t q : ℝ)
    (s : lev (Rest y) 0 ⊕ lev (Rest y) 2)
    (u : lev (Rest y) 1 ⊕ lev (Rest y) 1) :
    2*pairKernel α t q (splitTwo x y (.inl s)) (splitTwo x y (.inr u)) =
      doubleCross (z := lev (Rest y) 0) (crossOne (Rest y) t q) (2*(t+q)) s u := by
  rcases s with z|p <;> rcases u with u|v
  · change 2*(t*((((eIn x (eIn y z)).1) ∩ (eIn x (eOut y u)).1).card : ℝ)+q)=_
    rw [inter_in_in,inter_in_out,zero_set z]
    simp [doubleCross]
  · change 2*(t*((((eIn x (eIn y z)).1) ∩ (eOut x (eIn y v)).1).card : ℝ)+q)=_
    rw [inter_in_out,inter_in_in,zero_set z]
    simp [doubleCross]
  · change 2*(t*((((eOut x (eOut y p)).1) ∩ (eIn x (eOut y u)).1).card : ℝ)+q)=_
    rw [Finset.inter_comm,inter_in_out,inter_out_out,inter_one]
    rfl
  · change 2*(t*((((eOut x (eOut y p)).1) ∩ (eOut x (eIn y v)).1).card : ℝ)+q)=_
    rw [inter_out_out,Finset.inter_comm,inter_in_out,inter_one]
    rfl

lemma double_HY (α : Type) [Fintype α] [DecidableEq α] (x : α) (y : Rest x) (t q : ℝ)
    (ha : 2*gramA (Fintype.card (Rest y)) t ≤ 1)
    (hb : 2*(gramA (Fintype.card (Rest y)) t+
      (Fintype.card (Rest y) : ℝ)*
        (gramB (Fintype.card (Rest y)) t q+(2*(t+q))^2)) ≤ 1)
    {d : ℕ} : HY (d := d) (pairPotential α t q)
      (fun S => signD x S*signD y.1 S) := by
  apply bipartite_HY (splitTwo x y) _ _
    (doubleCross (z := lev (Rest y) 0) (crossOne (Rest y) t q) (2*(t+q)))
  · exact double_contraction (zero_card _) _ _ _ _ (crossOne_gram _ t q) ha
      (by simpa [one_card] using hb)
  · intro s u
    rw [splitTwo_even_sign,splitTwo_even_sign]
    ring
  · intro s u
    rw [splitTwo_odd_sign,splitTwo_odd_sign]
    ring
  · intro s u
    rw [splitTwo_even_sign,splitTwo_odd_sign]
    have hn : splitTwo x y (.inl s) ≠ splitTwo x y (.inr u) := by
      intro h
      have he := (splitTwo x y).injective h
      cases he
    rw [pairPotential_offdiag t q hn]
    have h := splitTwo_kernel x y t q s u
    linarith
  · intro s u
    rw [splitTwo_odd_sign,splitTwo_even_sign]
    rw [pairPotential_symm t q (splitTwo x y (.inr u))]
    have hn : splitTwo x y (.inl s) ≠ splitTwo x y (.inr u) := by
      intro h
      have he := (splitTwo x y).injective h
      cases he
    rw [pairPotential_offdiag t q hn]
    have h := splitTwo_kernel x y t q s u
    linarith

end FiniteJohnson.PairGeometry
