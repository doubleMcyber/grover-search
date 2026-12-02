import FiniteCell

/-! The normalized all-size two-target parity bound, via full-space Gram matrices. -/
open scoped Matrix
open QuantumComputation.Specs Operator ResourceCounting GroverLowerBound
open QuantumComputation.Specs.Grover (Var)
namespace FiniteJohnson.NormalizedTwo
open GroverParallel PairGram PairGeometry PairPolynomial FiniteCell

lemma gram_constant (v : ℕ) (t q : ℝ) :
    gramA v t+(v:ℝ)*gramB v t q = 2*((v:ℝ)-1)*(2*t+(v:ℝ)*q)^2 := by
  simp only [gramA,gramB,Nat.cast_choose_two]
  ring

lemma gram_double_constant (v : ℕ) (t q : ℝ) :
    2*(gramA v t+(v:ℝ)*(gramB v t q+(2*(t+q))^2)) =
      4*((v:ℝ)-1)*(2*t+(v:ℝ)*q)^2+8*(v:ℝ)*(t+q)^2 := by
  have h := gram_constant v t q
  nlinarith

lemma coefficient_mixes (N d₀ d₁ : ℝ) (hN : 4 ≤ N) :
    let t := d₁/(N-2)
    let q := 4*quadCoeff22 N d₀ d₁
    2*t+(N-1)*q=2*d₀/N ∧
    2*t+(N-2)*q=2*((N-2)*d₀/(N*(N-1))+d₁/((N-1)*(N-2))) ∧
    t+q=2*d₀/(N*(N-1))+(N-3)*d₁/((N-1)*(N-2)) := by
  have hn : N ≠ 0 := by linarith
  have hn1 : N-1 ≠ 0 := by linarith
  have hn2 : N-2 ≠ 0 := by linarith
  dsimp [quadCoeff22]
  constructor
  · field_simp [hn,hn1,hn2]
    ring
  constructor <;> field_simp [hn,hn1,hn2] <;> ring

lemma delta_forms (N : ℕ) :
    jdelta N 1 0 = (N:ℝ)/(2*Real.sqrt 2*Real.sqrt ((N:ℝ)-2)) ∧
    jdelta N 1 1 = ((N:ℝ)-2)/(2*Real.sqrt ((N:ℝ)-3)) := by
  have h₀ : jc N 1 0=2*((N:ℝ)-2) := by dsimp [jc]; norm_num; ring
  have h₁ : jc N 1 1=(N:ℝ)-3 := by dsimp [jc]; norm_num; ring
  constructor
  · simp only [jdelta,Nat.cast_zero,mul_zero,sub_zero,h₀,
      Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
    ring
  · simp only [jdelta,Nat.cast_one,mul_one,h₁]

noncomputable def twoWeights (c₀ c₁ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | 1 => c₁
  | _ => 0

lemma rational_weights_normalized (N : ℕ) (hN : 4 ≤ N) (c₀ c₁ : ℝ) :
    rationalWeights N (c₀*jdelta N 1 0) (c₁*jdelta N 1 1)=twoWeights c₀ c₁ := by
  funext i
  match i with
  | 0 => simp [rationalWeights,twoWeights,delta_zero_ne N hN]
  | 1 => simp [rationalWeights,twoWeights,delta_one_ne N hN]
  | i+2 => rfl

lemma normalized_gram (N : ℕ) (hN : 4 ≤ N) (c₀ c₁ : ℝ) :
    let d₀ := c₀*jdelta N 1 0
    let d₁ := c₁*jdelta N 1 1
    let t := d₁/((N:ℝ)-2)
    let q := 4*quadCoeff22 N d₀ d₁
    gramA (N-1) t=c₁^2 ∧
    gramA (N-1) t+((N-1:ℕ):ℝ)*gramB (N-1) t q=c₀^2 ∧
    2*gramA (N-2) t=2*c₁^2*((N:ℝ)-4)/((N:ℝ)-3) ∧
    2*(gramA (N-2) t+((N-2:ℕ):ℝ)*(gramB (N-2) t q+(2*(t+q))^2))=
      (edge22 N c₀ c₁ 0)^2+(edge22 N c₀ c₁ 1)^2 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℝ) ≠ 0 := by linarith
  have hn2 : (N:ℝ)-2 ≠ 0 := by linarith
  have hn3 : (N:ℝ)-3 ≠ 0 := by linarith
  have hc1 : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((N-2:ℕ):ℝ)=(N:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hu2 : (Real.sqrt ((N:ℝ)-2))^2=(N:ℝ)-2 := Real.sq_sqrt (by linarith)
  have hu3 : (Real.sqrt ((N:ℝ)-3))^2=(N:ℝ)-3 := Real.sq_sqrt (by linarith)
  have hr2 : Real.sqrt ((N:ℝ)-2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr3 : Real.sqrt ((N:ℝ)-3) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hrs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let d₀ := c₀*jdelta N 1 0
  let d₁ := c₁*jdelta N 1 1
  let t := d₁/((N:ℝ)-2)
  let q := 4*quadCoeff22 N d₀ d₁
  have hd₀ : d₀=(N:ℝ)*c₀/(2*Real.sqrt 2*Real.sqrt ((N:ℝ)-2)) := by
    dsimp [d₀]
    rw [(delta_forms N).1]
    ring
  have hd₁ : d₁=((N:ℝ)-2)*c₁/(2*Real.sqrt ((N:ℝ)-3)) := by
    dsimp [d₁]
    rw [(delta_forms N).2]
    ring
  have ht : t=c₁/(2*Real.sqrt ((N:ℝ)-3)) := by
    dsimp [t]
    rw [hd₁]
    field_simp [hn2]
  have hm := coefficient_mixes (N:ℝ) d₀ d₁ hn
  have hd : 2*d₀/(N:ℝ)=c₀/(Real.sqrt 2*Real.sqrt ((N:ℝ)-2)) := by
    rw [hd₀]
    field_simp [hn0]
  change gramA (N-1) t=c₁^2 ∧
    gramA (N-1) t+((N-1:ℕ):ℝ)*gramB (N-1) t q=c₀^2 ∧
    2*gramA (N-2) t=2*c₁^2*((N:ℝ)-4)/((N:ℝ)-3) ∧ _
  constructor
  · rw [gramA,hc1,ht,div_pow,mul_pow,hu3]
    field_simp [hn3]
    ring
  constructor
  · rw [gram_constant,hc1,hm.1,hd,div_pow,mul_pow,hs2,hu2]
    field_simp [hn2]
    ring
  constructor
  · rw [gramA,hc2,ht,div_pow,mul_pow,hu3]
    field_simp [hn3]
    ring
  · have he := normalized22_entries (N:ℝ) c₀ c₁ hn
    change 4*Real.sqrt ((N:ℝ)-3)*
      (((N:ℝ)-2)*((N:ℝ)*c₀/(2*Real.sqrt 2*Real.sqrt ((N:ℝ)-2)))/
        ((N:ℝ)*((N:ℝ)-1))+
        (((N:ℝ)-2)*c₁/(2*Real.sqrt ((N:ℝ)-3)))/(((N:ℝ)-1)*((N:ℝ)-2))) = _ ∧ _ at he
    rw [← hd₀,← hd₁] at he
    rw [gram_double_constant,hc2,hm.2.1,hm.2.2,← he.1,← he.2]
    simp only [mul_pow,hs2,hu2,hu3]
    ring

/-- Full-space HY for the original normalized two-target statement, for every N >= 4. -/
theorem twoTarget_full_HY (α : Type) [Fintype α] [DecidableEq α]
    (hN : 4 ≤ Fintype.card α) (B : Finset α) (hB : B.card ≤ 2)
    (c₀ c₁ : ℝ) (hc : 2*(c₀^2+c₁^2) ≤ 1) {d : ℕ} :
    HY (d := d) (gapPotential α 1 (twoWeights c₀ c₁))
      (fun S => (-1:ℝ)^((S.1 ∩ B).card)) := by
  let N := Fintype.card α
  let d₀ := c₀*jdelta N 1 0
  let d₁ := c₁*jdelta N 1 1
  let t := d₁/((N:ℝ)-2)
  let q := 4*quadCoeff22 N d₀ d₁
  have hnorm := normalized_gram N hN c₀ c₁
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have ha : 2*c₁^2*((N:ℝ)-4)/((N:ℝ)-3) ≤ 1 := by
    have hd : (0:ℝ) < (N:ℝ)-3 := by linarith
    rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg c₀,sq_nonneg c₁,
      mul_nonneg (show (0:ℝ) ≤ 1-2*c₁^2 by nlinarith [sq_nonneg c₀]) hd.le]
  have h₁ : gramA (N-1) t=c₁^2 := hnorm.1
  have h₂ : gramA (N-1) t+((N-1:ℕ):ℝ)*gramB (N-1) t q=c₀^2 := hnorm.2.1
  have h₃ : 2*gramA (N-2) t=2*c₁^2*((N:ℝ)-4)/((N:ℝ)-3) := hnorm.2.2.1
  have h₄ : 2*(gramA (N-2) t+((N-2:ℕ):ℝ)*(gramB (N-2) t q+(2*(t+q))^2)) =
      (edge22 N c₀ c₁ 0)^2+(edge22 N c₀ c₁ 1)^2 := hnorm.2.2.2
  have hh := full_HY_of_gram α hN t q
    (by rw [h₁]; nlinarith [sq_nonneg c₀])
    (by rw [h₂]; nlinarith [sq_nonneg c₁])
    (by rw [h₃]; exact ha)
    (by rw [h₄]; exact (edge22_sq_le N c₀ c₁ hn).trans hc) B hB (d := d)
  have hp := rational_potential α hN d₀ d₁
  rw [rational_weights_normalized N hN c₀ c₁] at hp
  rw [hp]
  have hs : productSign B=(fun S : lev α 2 => (-1:ℝ)^((S.1 ∩ B).card)) :=
    funext (productSign_parity B)
  rw [hs] at hh
  exact hh

/-- The original normalized two-target potential gives an unscaled finite
cost floor for the actual two-slot oracle at every admissible address size. -/
theorem finite_two_slot {n Q : ℕ} (hN : 4 ≤ 2^n) (c₀ c₁ : ℝ)
    (hc : 2*(c₀^2+c₁^2) ≤ 1)
    (c : OracleDynamicCircuit (Unitary (2^Q)) Var Q ((n+1)*2))
    (hmeets : MeetsFindAllSpec 2 c) (bound : ℝ)
    (hbound : AvgOracleCostBound 2
      (fun S => CostModel.ofEmbeddedOracle (groverParallelMarkingOracle 2 S))
      (fun S => programOf c S) bound) :
    gapValue (2^n) 1 (twoWeights c₀ c₁) ≤ bound := by
  apply generalized_finite_floor (n := n) (m := 2) (k := 1) (by simpa using hN)
    (twoWeights c₀ c₁) c hmeets
  · intro i r v
    apply ParitySlots.hH_parallel_parity
    intro B hB
    have hh := twoTarget_full_HY (Fin (2^n)) (by simpa using hN) B hB c₀ c₁ hc (d := 2^Q)
    have hr := HY_reindex (kEquiv n 2)
      (gapPotential (Fin (2^n)) 1 (twoWeights c₀ c₁))
      (fun S => (-1:ℝ)^((S.1 ∩ B).card)) hh
    have hs : ParitySlots.sigma B=(fun S : KSet n 2 => (-1:ℝ)^((S.1 ∩ B).card)) :=
      funext (ParitySlots.sigma_eq_parity B)
    rw [hs]
    exact hr
  · exact hbound

end FiniteJohnson.NormalizedTwo
