import PairPolynomial
import GeneralizedValue
import SpecBridge
import FindAllParityFloor

/-! A rational finite-size two-target, two-slot certificate. -/
open QuantumComputation.Specs Operator ResourceCounting GroverLowerBound
open QuantumComputation.Specs.Grover (Var)
open scoped Matrix
namespace FiniteJohnson.FiniteCell
open GroverParallel PairGram PairGeometry PairPolynomial

lemma productSign_parity {α : Type*} [DecidableEq α] (B : Finset α) (S : lev α 2) :
    productSign B S = (-1:ℝ)^((S.1 ∩ B).card) := by
  induction B using Finset.induction_on with
  | empty => simp [productSign]
  | @insert x B hx ih =>
    rw [productSign,Finset.prod_insert hx]
    change signD x S*productSign B S = _
    rw [ih]
    by_cases h : x ∈ S.1
    · have hI : S.1 ∩ insert x B=insert x (S.1 ∩ B) := by ext y; simp; aesop
      have hxI : x ∉ S.1 ∩ B := by simp [hx]
      rw [hI,Finset.card_insert_of_notMem hxI,pow_succ]
      simp only [signD,if_pos h]
      ring
    · have hI : S.1 ∩ insert x B=S.1 ∩ B := by ext y; simp; aesop
      rw [hI]
      simp [signD,h]

lemma full_HY_of_gram (α : Type) [Fintype α] [DecidableEq α] (hN : 4 ≤ Fintype.card α)
    (t q : ℝ)
    (h₁a : gramA (Fintype.card α-1) t ≤ 1)
    (h₁b : gramA (Fintype.card α-1) t+
      ((Fintype.card α-1 : ℕ):ℝ)*gramB (Fintype.card α-1) t q ≤ 1)
    (h₂a : 2*gramA (Fintype.card α-2) t ≤ 1)
    (h₂b : 2*(gramA (Fintype.card α-2) t+
      ((Fintype.card α-2 : ℕ):ℝ)*
        (gramB (Fintype.card α-2) t q+(2*(t+q))^2)) ≤ 1)
    (B : Finset α) (hB : B.card ≤ 2) {d : ℕ} :
    HY (d := d) (pairPotential α t q) (productSign B) := by
  have hcases : B.card=0 ∨ B.card=1 ∨ B.card=2 := by omega
  rcases hcases with h|h|h
  · have he : B=∅ := Finset.card_eq_zero.mp h
    subst B
    have hs : productSign (∅ : Finset α)=(fun _ : lev α 2 => (1:ℝ)) := by
      funext S
      simp [productSign]
    rw [hs]
    exact HY_const_one (d := d) (pairPotential α t q)
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    have hc : Fintype.card (Rest x)=Fintype.card α-1 := by
      have := card_rest x
      omega
    have hs : productSign ({x} : Finset α)=signD x := by
      funext S
      simp [productSign]
    rw [hs]
    exact single_HY α x t q (by simpa [hc] using h₁a)
      (by simpa [hc] using h₁b) (d := d)
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
    let y' : Rest x := ⟨y,Ne.symm hxy⟩
    have hc : Fintype.card (Rest y')=Fintype.card α-2 := by
      have := card_rest x
      have := card_rest y'
      omega
    have hs : productSign ({x,y} : Finset α)=(fun S => signD x S*signD y S) := by
      funext S
      simp [productSign,Finset.prod_pair hxy]
    rw [hs]
    exact double_HY α x y' t q (by simpa [hc] using h₂a) (by simpa [hc] using h₂b) (d := d)

noncomputable def certT : ℝ := (23/5)/(256-2)
noncomputable def certQ : ℝ := 4*quadCoeff22 256 (463/200) (23/5)

lemma certificate_256 :
    gramA 255 certT < 1 ∧ gramA 255 certT+255*gramB 255 certT certQ < 1 ∧
    2*gramA 254 certT < 1 ∧
    2*(gramA 254 certT+254*(gramB 254 certT certQ+(2*(certT+certQ))^2)) < 1 := by
  norm_num [gramA,gramB,certT,certQ,quadCoeff22,Nat.choose_two_right]

/-- The actual full-subset-space parity hypothesis at N=256. -/
theorem full_HY_256 (α : Type) [Fintype α] [DecidableEq α]
    (hα : Fintype.card α=256) (B : Finset α) (hB : B.card ≤ 2) {d : ℕ} :
    HY (d := d) (gapPotential α 1 (rationalWeights 256 (463/200) (23/5)))
      (fun S => (-1:ℝ)^((S.1 ∩ B).card)) := by
  have hN : 4 ≤ Fintype.card α := by omega
  have hpot := rational_potential α hN (463/200) (23/5)
  rw [hα] at hpot
  rw [hpot]
  have hc := certificate_256
  have hh := full_HY_of_gram α hN certT certQ
    (by simpa [hα] using hc.1.le) (by simpa [hα] using hc.2.1.le)
    (by simpa [hα] using hc.2.2.1.le) (by simpa [hα] using hc.2.2.2.le) B hB (d := d)
  have hs : productSign B=(fun S : lev α 2 => (-1:ℝ)^((S.1 ∩ B).card)) :=
    funext (productSign_parity B)
  rw [hs] at hh
  simpa only [certT,certQ,Nat.cast_ofNat] using hh

lemma value_256 : gapValue 256 1 (rationalWeights 256 (463/200) (23/5)) =
    14968379/2176000 := by
  have h₀ := rational_delta_zero 256 (by norm_num) (463/200) (23/5)
  have h₁ := rational_delta_one 256 (by norm_num) (463/200) (23/5)
  norm_num [gapValue,Finset.sum_range_succ,h₀,h₁,Nat.choose_two_right,
    Nat.choose_one_right,Nat.choose_zero_right]

/-- End-to-end finite-N lower bound against the unchanged find-all spec. -/
theorem finite_two_slot_256 {Q : ℕ}
    (c : OracleDynamicCircuit (Unitary (2^Q)) Var Q ((8+1)*2))
    (hmeets : MeetsFindAllSpec 2 c) (bound : ℝ)
    (hbound : AvgOracleCostBound 2
      (fun S => CostModel.ofEmbeddedOracle (groverParallelMarkingOracle 2 S))
      (fun S => programOf c S) bound) :
    (14968379/2176000:ℝ) ≤ bound := by
  rw [← value_256]
  apply generalized_finite_floor (n := 8) (m := 2) (k := 1) (by norm_num)
    (rationalWeights 256 (463/200) (23/5)) c hmeets
  · intro i r v
    apply ParitySlots.hH_parallel_parity
    intro B hB
    have hh := full_HY_256 (Fin (2^8)) (by norm_num) B hB (d := 2^Q)
    have hr := HY_reindex (kEquiv 8 2)
      (gapPotential (Fin (2^8)) 1 (rationalWeights 256 (463/200) (23/5)))
      (fun S => (-1:ℝ)^((S.1 ∩ B).card)) hh
    have hs : ParitySlots.sigma B=(fun S : KSet 8 2 => (-1:ℝ)^((S.1 ∩ B).card)) :=
      funext (ParitySlots.sigma_eq_parity B)
    rw [hs]
    exact hr
  · exact hbound

/-- The certified finite value exceeds the allC baseline comparison at N=256. -/
theorem finite_value_beats_allC_comparison :
    (4+2*Real.sqrt 2:ℝ) < 14968379/2176000 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  nlinarith

#print axioms full_HY_256
#print axioms finite_two_slot_256
#print axioms finite_value_beats_allC_comparison
end FiniteJohnson.FiniteCell
