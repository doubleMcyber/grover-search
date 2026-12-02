import ObjectiveFour
import GeneralRepresentation

/-! The complete specification bridge, with exactly RemainingTask44 pending. -/

open QuantumComputation.Specs Operator ResourceCounting Filter Real
open QuantumComputation.Specs.Grover (Var)
open scoped Topology NNReal NNRat Matrix
namespace FiniteJohnson.AsymptoticFour
open GroverParallel JointFindAllCore GeneralRepresentation

noncomputable def harmonic4 : ℝ := 1+1/Real.sqrt 2+1/Real.sqrt 3+1/2
noncomputable def baseline44 : ℝ := (Real.pi/4)*harmonic4/2
noncomputable def johnson44 : ℝ := objective44/baseline44

lemma baseline44_pos : 0 < baseline44 := by
  unfold baseline44 harmonic4
  positivity

lemma vanilla44 (n : ℕ) :
    vanillaFindAllCost n 4 4 = baseline44*Real.sqrt ((2^n:ℕ):ℝ) := by
  have hi : Finset.Icc 1 4 = {1,2,3,4} := by decide
  have hh : groverHarmonicSqrtSum 4 = harmonic4 := by
    norm_num [groverHarmonicSqrtSum,hi,harmonic4]
    ring
  unfold vanillaFindAllCost baseline44
  rw [hh]
  norm_num only [Nat.cast_ofNat]
  rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  push_cast
  ring

theorem task44_eventual_HY_all_dimensions (htask : RemainingTask44) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, max N₀ 8 ≤ N →
      ∀ B : Finset (Fin N), B.card ≤ 4 → ∀ d : ℕ,
        HY (d := d) (fun S T => gapPotential (Fin N) 3 c44 S T/(1+5*(C/(N:ℝ))))
          (fun S => (-1:ℝ)^((S.1 ∩ B).card)) := by
  obtain ⟨C,hC,N₀,hmodels⟩ := htask
  refine ⟨C,hC,N₀,?_⟩
  intro N hN B hB d
  obtain ⟨M,model,hE⟩ := hmodels N hN B hB
  apply model44_HY B hB model (C/(N:ℝ))
  · exact div_nonneg hC (Nat.cast_nonneg N)
  · exact hE

theorem finite_scaled_four {n Q : ℕ} (hN : 8 ≤ 2^n) (D : ℝ) (hD : 0 < D)
    (hY : ∀ B : Finset (Fin (2^n)), B.card ≤ 4 →
      HY (d := 2^Q) (fun S T => gapPotential (Fin (2^n)) 3 c44 S T/D)
        (fun S => (-1:ℝ)^((S.1 ∩ B).card)))
    (c : OracleDynamicCircuit (Unitary (2^Q)) Var Q ((n+1)*4))
    (hmeets : MeetsFindAllSpec 4 c) (bound : ℝ)
    (hbound : AvgOracleCostBound 4
      (fun S => CostModel.ofEmbeddedOracle (groverParallelMarkingOracle 4 S))
      (fun S => programOf c S) bound) : gapValue (2^n) 3 c44/D ≤ bound := by
  have hkN : 4 ≤ 2^n := by omega
  have hf := fa_floor_core_parity (by norm_num : 1 ≤ 4) hkN c hmeets
    (fun S T => gapPotential (Fin (2^n)) 3 c44 (kEquiv n 4 S) (kEquiv n 4 T)/D)
    (by
      intro B hB
      have hr := HY_reindex (kEquiv n 4)
        (fun S T => gapPotential (Fin (2^n)) 3 c44 S T/D)
        (fun S => (-1:ℝ)^((S.1 ∩ B).card)) (hY B hB)
      have hs : ParitySlots.sigma B=(fun S : KSet n 4 => (-1:ℝ)^((S.1 ∩ B).card)) :=
        funext (ParitySlots.sigma_eq_parity B)
      rw [hs]
      exact hr)
    (by intro S; simp [gapPotential_diag]) bound hbound
  have key : ∀ G : lev (Fin (2^n)) 4 → lev (Fin (2^n)) 4 → ℝ,
      ∑ S, ∑ T, G (kEquiv n 4 S) (kEquiv n 4 T) = ∑ S, ∑ T, G S T :=
    fun G =>
      (Finset.sum_congr rfl fun S _ => Equiv.sum_comp (kEquiv n 4) (fun T => G _ T)).trans
        (Equiv.sum_comp (kEquiv n 4) (fun S => ∑ T, G S T))
  rw [key (fun S T => gapPotential (Fin (2^n)) 3 c44 S T/D)] at hf
  let G : lev (Fin (2^n)) 4 → lev (Fin (2^n)) 4 → ℝ :=
    fun S T => gapPotential (Fin (2^n)) 3 c44 S T
  have hsum : (∑ S, ∑ T, G S T)=((2^n).choose 4:ℝ)*gapValue (2^n) 3 c44 := by
    simpa only [G,Fintype.card_fin] using gapPotential_sum (Fin (2^n)) 3 c44 (by simpa using hN)
  have hdiv : (∑ S, ∑ T, G S T/D)=(∑ S, ∑ T, G S T)/D := by
    simp only [Finset.sum_div]
  change (∑ S, ∑ T, G S T/D) ≤ ((2^n).choose 4:ℝ)*bound at hf
  rw [hdiv,hsum,mul_div_assoc] at hf
  have hpos : (0:ℝ) < ((2^n).choose 4:ℕ) := by
    exact_mod_cast Nat.choose_pos hkN
  exact le_of_mul_le_mul_left hf hpos

lemma scaled_objective_limit (C : ℝ) :
    Tendsto (fun N : ℕ => (gapValue N 3 c44/(1+5*(C/(N:ℝ))))/Real.sqrt (N:ℝ))
      atTop (𝓝 objective44) := by
  have hinv : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop))
  have hden : Tendsto (fun N : ℕ => 1+5*(C/(N:ℝ))) atTop (𝓝 (1:ℝ)) := by
    have h : Tendsto (fun N : ℕ => 1+5*(C*(1/(N:ℝ)))) atTop
        (𝓝 ((1:ℝ)+5*(C*0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul hinv))
    simpa [div_eq_mul_inv] using h
  have h := objective44_limit.div hden (by norm_num : (1:ℝ) ≠ 0)
  have heq : (fun N : ℕ => (gapValue N 3 c44/(1+5*(C/(N:ℝ))))/Real.sqrt (N:ℝ)) =
      (fun N : ℕ => (gapValue N 3 c44/Real.sqrt (N:ℝ))/(1+5*(C/(N:ℝ)))) := by
    ext N
    ring
  rw [heq]
  convert h using 1 <;> first | rfl | (ext N; rfl) | simp only [div_one]

/-- The representation premise is explicit and is the only pending task. -/
theorem solvesFindAll_four_four_of_representation (htask : RemainingTask44)
    (F : FindAllFiller) (hF : SolvesFindAll F) (hcell : F.cells 4 4 = true) :
    johnson44 ≤ (F.relCost 4 4:ℝ) := by
  obtain ⟨C,hC,N₀,hHY⟩ := task44_eventual_HY_all_dimensions htask
  obtain ⟨hcor,hcost⟩ := hF
  obtain ⟨n₀,hn₀⟩ := hcost hcell
  have hpow : Tendsto (fun n : ℕ => (2^n:ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self : n < 2^n).le) tendsto_id
  have hlim := (scaled_objective_limit C).comp hpow
  have hfinite : ∀ᶠ n : ℕ in atTop,
      (gapValue (2^n) 3 c44/(1+5*(C/((2^n:ℕ):ℝ))))/Real.sqrt ((2^n:ℕ):ℝ) ≤
        (F.relCost 4 4:ℝ)*baseline44 := by
    filter_upwards [eventually_ge_atTop (max n₀ (max N₀ 8))] with n hn
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have hnN : max N₀ 8 ≤ n := (le_max_right _ _).trans hn
    have hN : max N₀ 8 ≤ 2^n := hnN.trans (Nat.lt_two_pow_self.le)
    have hN8 : 8 ≤ 2^n := (le_max_right _ _).trans hN
    have hkN : 4 ≤ 2^n := by omega
    have hmeets : MeetsFindAllSpec 4 (F.circuit n 4 4) :=
      fun S hS => hcor (by omega) hcell hkN hS
    have hD : 0 < 1+5*(C/((2^n:ℕ):ℝ)) := by positivity
    have hf := finite_scaled_four hN8 _ hD
      (fun B hB => hHY (2^n) hN B hB _) (F.circuit n 4 4) hmeets
      ((F.relCost 4 4:ℝ)*vanillaFindAllCost n 4 4) (hn₀ n hn0 hkN)
    have hs : 0 < Real.sqrt ((2^n:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hs]
    rw [vanilla44] at hf
    nlinarith [hf]
  apply (div_le_iff₀ baseline44_pos).mpr
  exact le_of_tendsto hlim hfinite

theorem johnson44_gt_allC : (11454/10000:ℝ)*(1/Real.pi) < johnson44 :=
  cell_4_4_strict_beats_allC

theorem johnson44_closed_form :
    johnson44=4*(4083/20000+(1953/10000)/Real.sqrt 3+(1511/10000)/Real.sqrt 2+467/1250)/
      (Real.pi*(3/2+1/Real.sqrt 2+1/Real.sqrt 3)) := by
  have hH : (0:ℝ) < 3/2+1/Real.sqrt 2+1/Real.sqrt 3 := by positivity
  unfold johnson44 objective44 baseline44 harmonic4
  norm_num only [c44]
  field_simp [Real.pi_pos.ne',hH.ne'] <;> ring

theorem allD44_lt_allC : (1/2+1/Real.pi)/harmonic4 < 1/Real.pi := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu2 : Real.sqrt 2 < (10/7:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu3 : Real.sqrt 3 < (7/4:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hl2 : (7/10:ℝ) < 1/Real.sqrt 2 := by
    rw [lt_div_iff₀ hs2]; linarith
  have hl3 : (4/7:ℝ) < 1/Real.sqrt 3 := by
    rw [lt_div_iff₀ hs3]; linarith
  have hh : (0:ℝ) < harmonic4 := by unfold harmonic4; positivity
  rw [div_lt_iff₀ hh]
  have he : (1/Real.pi)*harmonic4=harmonic4/Real.pi := by ring
  rw [he,lt_div_iff₀ Real.pi_pos]
  have hm : (1/2+1/Real.pi)*Real.pi=Real.pi/2+1 := by
    field_simp [Real.pi_pos.ne']
  rw [hm]
  unfold harmonic4
  linarith [Real.pi_lt_d2]

theorem johnson44_gt_allD : (1/2+1/Real.pi)/harmonic4 < johnson44 := by
  have hp : (0:ℝ) < 1/Real.pi := by positivity
  have h := johnson44_gt_allC
  exact allD44_lt_allC.trans (by linarith)

end FiniteJohnson.AsymptoticFour
