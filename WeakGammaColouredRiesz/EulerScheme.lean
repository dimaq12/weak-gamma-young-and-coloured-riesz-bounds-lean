import Mathlib

/-!
# Finite systems with multiplicative noise: the Euler scheme

For a finite system `dX_i = b_i(X) dt + G_i(X) dW_i`, where `W` is a process with independent
increments (for instance a linear image of Brownian motions), we study the Euler scheme
`X_{j+1} = X_j + δ b(X_j) + G(X_j) (W_{(j+1)δ} - W_{jδ})`.  This file contains the second moment
estimates.  No stochastic integral and no differential equation is used.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace WeakGammaColouredRiesz

variable {Ω I : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Pr : Measure Ω}
  [Fintype I]

/-! ### One step -/

section OneStep

/-- `ζ` has mean zero, second moment at most `v`, fourth moment at most `v₄`, and is independent of
`m₀`. -/
structure Increment {Ω : Type*} (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (Pr : Measure Ω)
    (ζ : Ω → ℝ) (v v₄ : ℝ) : Prop where
  meas : Measurable ζ
  indep : Indep m₀ (MeasurableSpace.comap ζ inferInstance) Pr
  int4 : Integrable (fun ω => ζ ω ^ 4) Pr
  mean : ∫ ω, ζ ω ∂Pr = 0
  sq : ∫ ω, ζ ω ^ 2 ∂Pr ≤ v
  fourth : ∫ ω, ζ ω ^ 4 ∂Pr ≤ v₄

variable [IsProbabilityMeasure Pr]

lemma Increment.int2 {ζ : Ω → ℝ} {v v₄ : ℝ} (h : Increment m₀ Pr ζ v v₄) :
    Integrable (fun ω => ζ ω ^ 2) Pr := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h.int4)
    (h.meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (ζ ω ^ 2 - 1)]

lemma Increment.int1 {ζ : Ω → ℝ} {v v₄ : ℝ} (h : Increment m₀ Pr ζ v v₄) : Integrable ζ Pr := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h.int2) h.meas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|ζ ω| - 1), sq_abs (ζ ω)]

lemma integral_mul_of_indep (hm : m₀ ≤ mΩ) {ζ : Ω → ℝ} {v v₄ : ℝ} (h : Increment m₀ Pr ζ v v₄)
    {g : Ω → ℝ} (hg : Measurable[m₀] g) (hgi : Integrable g Pr) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφi : Integrable (fun ω => φ (ζ ω)) Pr) :
    Integrable (fun ω => g ω * φ (ζ ω)) Pr ∧
      ∫ ω, g ω * φ (ζ ω) ∂Pr = (∫ ω, g ω ∂Pr) * ∫ ω, φ (ζ ω) ∂Pr := by
  have hind : IndepFun g (fun ω => φ (ζ ω)) Pr := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h.indep ?_) hg.comap_le
    exact (hφ.comp (comap_measurable ζ)).comap_le
  exact ⟨hind.integrable_mul hgi hφi,
    hind.integral_fun_mul_eq_mul_integral hgi.aestronglyMeasurable hφi.aestronglyMeasurable⟩

/-- Orthogonality of the increment to the past. -/
lemma second_moment_step (hm : m₀ ≤ mΩ) {ζ : Ω → ℝ} {v v₄ : ℝ} (h : Increment m₀ Pr ζ v v₄)
    {A N : Ω → ℝ} (hA : Measurable[m₀] A) (hN : Measurable[m₀] N) (hA2 : MemLp A 2 Pr)
    (hN2 : MemLp N 2 Pr) :
    MemLp (fun ω => A ω + N ω * ζ ω) 2 Pr ∧
      ∫ ω, (A ω + N ω * ζ ω) ^ 2 ∂Pr ≤ ∫ ω, A ω ^ 2 ∂Pr + v * ∫ ω, N ω ^ 2 ∂Pr := by
  have h1 := integral_mul_of_indep hm h (g := fun ω => 2 * (A ω * N ω))
    ((hA.mul hN).const_mul 2) ((hA2.integrable_mul hN2).const_mul 2) measurable_id h.int1
  have h2 := integral_mul_of_indep hm h (g := fun ω => N ω ^ 2) (hN.pow_const 2) hN2.integrable_sq
    (measurable_id.pow_const 2) h.int2
  simp only [id] at h1 h2
  have e : ∀ ω, (A ω + N ω * ζ ω) ^ 2 =
      A ω ^ 2 + 2 * (A ω * N ω) * ζ ω + N ω ^ 2 * ζ ω ^ 2 := fun ω => by ring
  have i3 : Integrable (fun ω => (A ω + N ω * ζ ω) ^ 2) Pr := by
    simp_rw [e]
    exact (hA2.integrable_sq.add h1.1).add h2.1
  refine ⟨?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq ?_).2 i3
    exact ((hA.mono hm le_rfl).add ((hN.mono hm le_rfl).mul h.meas)).aestronglyMeasurable
  · simp_rw [e]
    have i12 : Integrable (fun ω => A ω ^ 2 + 2 * (A ω * N ω) * ζ ω) Pr :=
      hA2.integrable_sq.add h1.1
    rw [integral_add i12 h2.1, integral_add hA2.integrable_sq h1.1, h1.2,
      h2.2, h.mean, mul_zero, add_zero, mul_comm v]
    have : 0 ≤ ∫ ω, N ω ^ 2 ∂Pr := integral_nonneg fun ω => sq_nonneg _
    gcongr
    exact h.sq

end OneStep

/-! ### Coefficients and the scheme -/

/-- Lipschitz coefficients with a growth constant. -/
structure Coefficients (b G : (I → ℝ) → I → ℝ) (L B : ℝ) : Prop where
  L_nonneg : 0 ≤ L
  B_nonneg : 0 ≤ B
  drift_lip : ∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|
  noise_lip : ∀ x y i, |G x i - G y i| ≤ L * ∑ j, |x j - y j|
  drift_growth : ∀ x, ∑ i, b x i ^ 2 ≤ B * (1 + ∑ i, x i ^ 2)
  noise_growth : ∀ x, ∑ i, G x i ^ 2 ≤ B * (1 + ∑ i, x i ^ 2)

lemma sum_abs_sq_le (x : I → ℝ) : (∑ i, |x i|) ^ 2 ≤ Fintype.card I * ∑ i, x i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
  simpa [sq_abs] using this

lemma growth_of_lipschitz {b : (I → ℝ) → I → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) (x : I → ℝ) :
    ∑ i, b x i ^ 2 ≤ (2 * ∑ i, b 0 i ^ 2 + 2 * L ^ 2 * (Fintype.card I : ℝ) ^ 2) *
      (1 + ∑ i, x i ^ 2) := by
  have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb0 : 0 ≤ ∑ i, b 0 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ∀ i, b x i ^ 2 ≤ 2 * b 0 i ^ 2 + 2 * (L ^ 2 * (Fintype.card I * ∑ i, x i ^ 2)) := by
    intro i
    have h2 := h x 0 i
    simp only [Pi.zero_apply, sub_zero] at h2
    have h3 : (b x i - b 0 i) ^ 2 ≤ L ^ 2 * (Fintype.card I * ∑ i, x i ^ 2) := by
      rw [← sq_abs]
      calc _ ≤ (L * ∑ j, |x j|) ^ 2 := by gcongr
        _ = L ^ 2 * (∑ j, |x j|) ^ 2 := by ring
        _ ≤ _ := by gcongr; exact sum_abs_sq_le x
    nlinarith [sq_nonneg (b x i - 2 * b 0 i)]
  calc _ ≤ ∑ i, (2 * b 0 i ^ 2 + 2 * (L ^ 2 * (Fintype.card I * ∑ i, x i ^ 2))) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * ∑ i, b 0 i ^ 2 + 2 * L ^ 2 * (Fintype.card I : ℝ) ^ 2 * ∑ i, x i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring
    _ ≤ _ := by
        have h4 : 0 ≤ L ^ 2 * (Fintype.card I : ℝ) ^ 2 := by positivity
        nlinarith [mul_nonneg hb0 hs, h4]

/-- Lipschitz coefficients always satisfy the growth condition for some constant. -/
theorem exists_coefficients {b G : (I → ℝ) → I → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|)
    (hG : ∀ x y i, |G x i - G y i| ≤ L * ∑ j, |x j - y j|) : ∃ B, Coefficients b G L B := by
  have h1 : 0 ≤ ∑ i, b 0 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, G 0 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨(2 * ∑ i, b 0 i ^ 2 + 2 * L ^ 2 * (Fintype.card I : ℝ) ^ 2) + 2 * ∑ i, G 0 i ^ 2,
    hL, by positivity, hb, hG, fun x => ?_, fun x => ?_⟩
  · refine (growth_of_lipschitz hL hb x).trans ?_
    have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · refine (growth_of_lipschitz hL hG x).trans ?_
    have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

lemma continuous_of_lipschitz {b : (I → ℝ) → I → ℝ} {L : ℝ}
    (h : ∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) (i : I) : Continuous fun x => b x i := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun x : I → ℝ => L * ∑ j, |x j - y j| := by fun_prop
  have := hc.tendsto y
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x => h x y i) this

/-- The Euler scheme with step `δ`, increments `ζ` and initial value `X₀`. -/
def euler (b G : (I → ℝ) → I → ℝ) (δ : ℝ) (ζ : ℕ → Ω → I → ℝ) (X₀ : Ω → I → ℝ) : ℕ → Ω → I → ℝ
  | 0 => X₀
  | j + 1 => fun ω i => euler b G δ ζ X₀ j ω i + δ * b (euler b G δ ζ X₀ j ω) i +
      G (euler b G δ ζ X₀ j ω) i * ζ j ω i

/-- The increments for the scheme with step `δ`: adapted to a filtration, independent of the past,
centred, with second moments at most `κ δ` and fourth moments at most `κ₄ δ²`. -/
structure StepNoise (Pr : Measure Ω) (ℱ : Filtration ℕ mΩ) (ζ : ℕ → Ω → I → ℝ) (δ κ κ₄ : ℝ) :
    Prop where
  adapted : ∀ j i, Measurable[ℱ (j + 1)] fun ω => ζ j ω i
  incr : ∀ j i, Increment (ℱ j) Pr (fun ω => ζ j ω i) (κ * δ) (κ₄ * δ ^ 2)

section Scheme

variable [IsProbabilityMeasure Pr] {b G : (I → ℝ) → I → ℝ} {L B δ κ κ₄ : ℝ} {ℱ : Filtration ℕ mΩ}
  {ζ : ℕ → Ω → I → ℝ} {X₀ : Ω → I → ℝ}

/-- `E |X|²`. -/
noncomputable def meanSq (Pr : Measure Ω) (X : Ω → I → ℝ) : ℝ := ∑ i, ∫ ω, X ω i ^ 2 ∂Pr

omit [IsProbabilityMeasure Pr] in
lemma meanSq_nonneg (X : Ω → I → ℝ) : 0 ≤ meanSq Pr X :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _

lemma measurable_pi_of {m : MeasurableSpace Ω} {X : Ω → I → ℝ}
    (hX : ∀ i, Measurable[m] fun ω => X ω i) : Measurable[m] X :=
  @Measurable.of_eval Ω I (fun _ => ℝ) m _ X hX

lemma euler_measurable (hc : Coefficients b G L B) (hζ : StepNoise Pr ℱ ζ δ κ κ₄)
    (hX₀ : ∀ i, Measurable[ℱ 0] fun ω => X₀ ω i) (j : ℕ) :
    ∀ i, Measurable[ℱ j] fun ω => euler b G δ ζ X₀ j ω i := by
  induction j with
  | zero => exact hX₀
  | succ j ih =>
    intro i
    have hX := measurable_pi_of ih
    have h1 := (continuous_of_lipschitz hc.drift_lip i).measurable.comp hX
    have h2 := (continuous_of_lipschitz hc.noise_lip i).measurable.comp hX
    have hle : ℱ j ≤ ℱ (j + 1) := ℱ.mono (Nat.le_succ j)
    exact (((ih i).add (h1.const_mul δ)).mono hle le_rfl).add
      ((h2.mono hle le_rfl).mul (hζ.adapted j i))

lemma memLp_of_growth {X : Ω → I → ℝ} (hX : ∀ i, Measurable fun ω => X ω i)
    (hX2 : ∀ i, MemLp (fun ω => X ω i) 2 Pr) {g : (I → ℝ) → I → ℝ} (hg : ∀ i, Measurable fun x => g x i)
    (hgB : ∀ x, ∑ i, g x i ^ 2 ≤ B * (1 + ∑ i, x i ^ 2)) (i : I) :
    MemLp (fun ω => g (X ω) i) 2 Pr := by
  have hm : Measurable fun ω => g (X ω) i := (hg i).comp (measurable_pi_of hX)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  have hi : Integrable (fun ω => B * (1 + ∑ i, X ω i ^ 2)) Pr :=
    ((integrable_const _).add (integrable_finsetSum _ fun i _ => (hX2 i).integrable_sq)).const_mul _
  refine hi.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun i => g (X ω) i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (hgB _)

lemma sum_integral_growth {X : Ω → I → ℝ} (hX : ∀ i, Measurable fun ω => X ω i)
    (hX2 : ∀ i, MemLp (fun ω => X ω i) 2 Pr) {g : (I → ℝ) → I → ℝ} (hg : ∀ i, Measurable fun x => g x i)
    (hgB : ∀ x, ∑ i, g x i ^ 2 ≤ B * (1 + ∑ i, x i ^ 2)) :
    ∑ i, ∫ ω, g (X ω) i ^ 2 ∂Pr ≤ B * (1 + meanSq Pr X) := by
  have hgi := fun i => (memLp_of_growth hX hX2 hg hgB i).integrable_sq
  have hsi : Integrable (fun ω => ∑ i, X ω i ^ 2) Pr :=
    integrable_finsetSum _ fun i _ => (hX2 i).integrable_sq
  rw [← integral_finsetSum _ fun i _ => hgi i]
  calc _ ≤ ∫ ω, B * (1 + ∑ i, X ω i ^ 2) ∂Pr :=
        integral_mono (integrable_finsetSum _ fun i _ => hgi i)
          (((integrable_const _).add hsi).const_mul _) fun ω => hgB (X ω)
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const _) hsi,
          integral_finsetSum _ fun i _ => (hX2 i).integrable_sq]
        simp [meanSq]

/-- Growth of the second moment in one step. -/
lemma euler_moment (hc : Coefficients b G L B) (hζ : StepNoise Pr ℱ ζ δ κ κ₄) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hκ : 0 ≤ κ) (hX₀ : ∀ i, Measurable[ℱ 0] fun ω => X₀ ω i)
    (hX₀2 : ∀ i, MemLp (fun ω => X₀ ω i) 2 Pr) (j : ℕ) :
    (∀ i, MemLp (fun ω => euler b G δ ζ X₀ j ω i) 2 Pr) ∧
      meanSq Pr (euler b G δ ζ X₀ j) + 1 ≤
        (1 + δ * (1 + 2 * B + κ * B)) ^ j * (meanSq Pr X₀ + 1) := by
  induction j with
  | zero => exact ⟨hX₀2, by simp [euler]⟩
  | succ j ih =>
    set X := euler b G δ ζ X₀ j with hXdef
    have hB := hc.B_nonneg
    have hXm := euler_measurable hc hζ hX₀ j
    have hXm' : ∀ i, Measurable fun ω => X ω i := fun i => (hXm i).mono (ℱ.le j) le_rfl
    have hbm : ∀ i, Measurable fun x => b x i := fun i =>
      (continuous_of_lipschitz hc.drift_lip i).measurable
    have hGm : ∀ i, Measurable fun x => G x i := fun i =>
      (continuous_of_lipschitz hc.noise_lip i).measurable
    have hb2 := memLp_of_growth hXm' ih.1 hbm hc.drift_growth
    have hG2 := memLp_of_growth hXm' ih.1 hGm hc.noise_growth
    have hbs := sum_integral_growth hXm' ih.1 hbm hc.drift_growth
    have hGs := sum_integral_growth hXm' ih.1 hGm hc.noise_growth
    have step := fun i => second_moment_step (ℱ.le j) (hζ.incr j i)
      (A := fun ω => X ω i + δ * b (X ω) i) (N := fun ω => G (X ω) i)
      ((hXm i).add (((hbm i).comp (measurable_pi_of hXm)).const_mul δ))
      ((hGm i).comp (measurable_pi_of hXm)) ((ih.1 i).add ((hb2 i).const_mul δ)) (hG2 i)
    refine ⟨fun i => (step i).1, ?_⟩
    have hA : ∀ i, ∫ ω, (X ω i + δ * b (X ω) i) ^ 2 ∂Pr ≤
        (1 + δ) * ∫ ω, X ω i ^ 2 ∂Pr + 2 * δ * ∫ ω, b (X ω) i ^ 2 ∂Pr := by
      intro i
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((ih.1 i).integrable_sq.const_mul _) ((hb2 i).integrable_sq.const_mul _)]
      refine integral_mono ((ih.1 i).add ((hb2 i).const_mul δ)).integrable_sq
        (((ih.1 i).integrable_sq.const_mul _).add ((hb2 i).integrable_sq.const_mul _)) fun ω => ?_
      simp only [Pi.add_apply]
      nlinarith [mul_nonneg hδ (sq_nonneg (X ω i - b (X ω) i)),
        mul_nonneg (mul_nonneg hδ (sub_nonneg.2 hδ1)) (sq_nonneg (b (X ω) i))]
    have hsum : meanSq Pr (euler b G δ ζ X₀ (j + 1)) ≤
        (1 + δ) * meanSq Pr X + 2 * δ * (B * (1 + meanSq Pr X)) +
          κ * δ * (B * (1 + meanSq Pr X)) := by
      calc _ ≤ ∑ i, (((1 + δ) * ∫ ω, X ω i ^ 2 ∂Pr + 2 * δ * ∫ ω, b (X ω) i ^ 2 ∂Pr) +
            κ * δ * ∫ ω, G (X ω) i ^ 2 ∂Pr) :=
            Finset.sum_le_sum fun i _ => (step i).2.trans (by gcongr; exact hA i)
        _ = (1 + δ) * meanSq Pr X + 2 * δ * ∑ i, ∫ ω, b (X ω) i ^ 2 ∂Pr +
            κ * δ * ∑ i, ∫ ω, G (X ω) i ^ 2 ∂Pr := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.mul_sum, meanSq]
        _ ≤ _ := by gcongr
    have hm0 := meanSq_nonneg (Pr := Pr) X
    calc _ ≤ (1 + δ * (1 + 2 * B + κ * B)) * (meanSq Pr X + 1) := by nlinarith
      _ ≤ (1 + δ * (1 + 2 * B + κ * B)) *
          ((1 + δ * (1 + 2 * B + κ * B)) ^ j * (meanSq Pr X₀ + 1)) := by
          gcongr
          exact ih.2
      _ = _ := by ring

lemma one_add_pow_le_exp {a : ℝ} (ha : 0 ≤ a) {δ T : ℝ} (hδ : 0 ≤ δ) {j : ℕ} (hj : j * δ ≤ T) :
    (1 + δ * a) ^ j ≤ Real.exp (a * T) := by
  calc _ ≤ Real.exp (δ * a) ^ j := by
        gcongr
        linarith [Real.add_one_le_exp (δ * a)]
    _ = Real.exp (j * (δ * a)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        nlinarith

/-- A recursion with a perturbation of second order. -/
lemma recursion_bound {d : ℕ → ℝ} {a c δ T : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hδ : 0 ≤ δ) {N : ℕ}
    (hN : N * δ ≤ T) (h : ∀ j < N, d (j + 1) ≤ (1 + δ * a) * d j + δ ^ 2 * c) (h0 : 0 ≤ d 0) :
    ∀ j ≤ N, d j ≤ Real.exp (a * T) * (d 0 + T * δ * c) := by
  have key : ∀ j ≤ N, d j ≤ (1 + δ * a) ^ j * (d 0 + j * (δ ^ 2 * c)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h j (by omega)
      have h3 : 1 ≤ (1 + δ * a) ^ (j + 1) := one_le_pow₀ (by nlinarith [mul_nonneg hδ ha])
      have h4 : 0 ≤ δ ^ 2 * c := by positivity
      calc _ ≤ (1 + δ * a) * ((1 + δ * a) ^ j * (d 0 + j * (δ ^ 2 * c))) + δ ^ 2 * c := by
            refine h2.trans ?_
            gcongr
        _ ≤ (1 + δ * a) ^ (j + 1) * (d 0 + j * (δ ^ 2 * c)) + (1 + δ * a) ^ (j + 1) * (δ ^ 2 * c) := by
            have h5 : 1 * (δ ^ 2 * c) ≤ (1 + δ * a) ^ (j + 1) * (δ ^ 2 * c) :=
              mul_le_mul_of_nonneg_right h3 h4
            have h6 : (1 + δ * a) * ((1 + δ * a) ^ j * (d 0 + j * (δ ^ 2 * c))) =
                (1 + δ * a) ^ (j + 1) * (d 0 + j * (δ ^ 2 * c)) := by ring
            rw [h6]
            linarith
        _ = _ := by push_cast; ring
  intro j hj
  have hjT : (j : ℝ) * δ ≤ T := le_trans (by gcongr) hN
  have hT : 0 ≤ T := le_trans (by positivity) hjT
  refine (key j hj).trans ?_
  have h1 : (j : ℝ) * (δ ^ 2 * c) ≤ T * δ * c := by
    calc (j : ℝ) * (δ ^ 2 * c) = (j * δ) * δ * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjT hδ) hc
  exact mul_le_mul (one_add_pow_le_exp ha hδ hjT) (by linarith) (by positivity)
    (Real.exp_pos _).le

end Scheme

end WeakGammaColouredRiesz
