import WeakGammaColouredRiesz.EulerScheme

/-!
# The negative part along the Euler scheme

For a quasi-positive drift and a noise coefficient with `|G_i(x)| ≤ L |x_i|` the mean square of the
negative part of the Euler scheme is at most of the order of the step size.  The scheme itself does
not preserve the cone.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace WeakGammaColouredRiesz

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] {Pr : Measure Ω} [Fintype I]

/-- The negative part of a real number, `max (-u) 0`. -/
def np (u : ℝ) : ℝ := max (-u) 0

lemma np_nonneg (u : ℝ) : 0 ≤ np u := le_max_right _ _

lemma np_of_nonneg {u : ℝ} (h : 0 ≤ u) : np u = 0 := max_eq_right (by linarith)

lemma np_of_nonpos {u : ℝ} (h : u ≤ 0) : np u = -u := max_eq_left (by linarith)

lemma np_sq_le (u : ℝ) : np u ^ 2 ≤ u ^ 2 := by
  rcases le_total 0 u with h | h
  · rw [np_of_nonneg h]; nlinarith [sq_nonneg u]
  · rw [np_of_nonpos h]; nlinarith

@[fun_prop]
lemma continuous_np : Continuous np := by unfold np; fun_prop

/-- The drift points into the nonnegative cone on its boundary. -/
def QuasiPositive (b : (I → ℝ) → I → ℝ) : Prop :=
  ∀ x i, (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b x i

lemma drift_lower_bound {b : (I → ℝ) → I → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x y i, |b x i - b y i| ≤ L * ∑ j, |x j - y j|) (hq : QuasiPositive b) (x : I → ℝ)
    (i : I) : -(L * (max (x i) 0 + ∑ j, np (x j))) ≤ b x i := by
  classical
  set z : I → ℝ := Function.update (fun j => max (x j) 0) i 0 with hz
  have h0 : 0 ≤ b z i := by
    refine hq z i (fun j => ?_) (by simp [hz])
    by_cases hj : j = i
    · subst hj; simp [hz]
    · simp [hz, hj]
  have h1 : ∑ j, |x j - z j| ≤ max (x i) 0 + ∑ j, np (x j) := by
    have h2 : ∀ j, |x j - z j| ≤ (if j = i then max (x i) 0 else 0) + np (x j) := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [hz, Function.update_self, sub_zero, ite_true]
        rcases le_total 0 (x j) with h | h
        · rw [abs_of_nonneg h, max_eq_left h, np_of_nonneg h, add_zero]
        · rw [abs_of_nonpos h, max_eq_right h, np_of_nonpos h, zero_add]
      · simp only [hz, Function.update_of_ne hj, ite_eq_right hj, zero_add]
        rcases le_total 0 (x j) with h | h
        · rw [max_eq_left h, np_of_nonneg h]; simp
        · rw [max_eq_right h, np_of_nonpos h, sub_zero, abs_of_nonpos h]
    calc _ ≤ ∑ j, ((if j = i then max (x i) 0 else 0) + np (x j)) :=
          Finset.sum_le_sum fun j _ => h2 j
      _ = _ := by simp [Finset.sum_add_distrib]
  have h3 := (abs_le.1 (hb x z i)).1
  have h4 : L * ∑ j, |x j - z j| ≤ L * (max (x i) 0 + ∑ j, np (x j)) := by gcongr
  linarith

/-- The pointwise estimate for one step.  Here `u` is the present value of a component, `β` the
drift, `g` the noise coefficient, `z` the increment and `S` the sum of the negative parts. -/
lemma np_step {u β g z δ L S : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hS : 0 ≤ S) (hδL : δ * L ≤ 1 / 2)
    (hβ : -(L * (max u 0 + S)) ≤ β) (hg : |g| ≤ L * |u|) :
    np (u + δ * β + g * z) ^ 2 ≤ np u ^ 2 + 2 * δ * L * (np u * S) + δ ^ 2 * β ^ 2 +
      2 * δ ^ 2 * L ^ 2 * S ^ 2 + L ^ 2 * np u ^ 2 * z ^ 2 + L ^ 4 / 2 * u ^ 2 * z ^ 4 +
      (if u < 0 then 2 * (u + δ * β) * g else 0) * z := by
  have p1 : 0 ≤ δ ^ 2 * β ^ 2 := by positivity
  have p2 : 0 ≤ 2 * δ ^ 2 * L ^ 2 * S ^ 2 := by positivity
  have p3 : 0 ≤ L ^ 4 / 2 * u ^ 2 * z ^ 4 := by positivity
  have hg2 : g ^ 2 ≤ L ^ 2 * u ^ 2 := by
    rw [← sq_abs g, ← sq_abs u, ← mul_pow]; gcongr
  by_cases hu : u < 0
  · rw [ite_eq_left hu, np_of_nonpos hu.le]
    rw [max_eq_right hu.le, zero_add] at hβ
    have h1 := np_sq_le (u + δ * β + g * z)
    have h2 : g ^ 2 * z ^ 2 ≤ L ^ 2 * (-u) ^ 2 * z ^ 2 := by
      rw [neg_sq]; gcongr
    have h3 : δ * (u * β) ≤ δ * (L * (-u * S)) := by
      have : 0 ≤ (-u) * (β + L * S) := mul_nonneg (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) hδ
    nlinarith
  · rw [not_lt] at hu
    rw [ite_eq_right (not_lt.2 hu), np_of_nonneg hu, zero_mul]
    rw [max_eq_left hu] at hβ
    rw [abs_of_nonneg hu] at hg
    -- the negative part is at most `δ L S + u L² z² / 2`
    have h1 : np (u + δ * β + g * z) ≤ δ * L * S + u * (L ^ 2 * z ^ 2 / 2) := by
      refine max_le ?_ (by positivity)
      have e1 : -(g * z) ≤ u * (L * |z|) := by
        calc -(g * z) ≤ |g * z| := neg_le_abs _
          _ = |g| * |z| := abs_mul _ _
          _ ≤ L * u * |z| := by gcongr
          _ = _ := by ring
      have e2 : -(δ * β) ≤ δ * L * u + δ * L * S := by nlinarith
      have e3 : δ * L * u ≤ 1 / 2 * u := by gcongr
      have e4 : L * |z| - 1 / 2 ≤ L ^ 2 * z ^ 2 / 2 := by
        nlinarith [sq_nonneg (L * |z| - 1), sq_abs z]
      have e5 : u * (L * |z| - 1 / 2) ≤ u * (L ^ 2 * z ^ 2 / 2) := by gcongr
      nlinarith
    have h2 : np (u + δ * β + g * z) ^ 2 ≤ (δ * L * S + u * (L ^ 2 * z ^ 2 / 2)) ^ 2 := by
      have := np_nonneg (u + δ * β + g * z)
      gcongr
    nlinarith [sq_nonneg (δ * L * S - u * (L ^ 2 * z ^ 2 / 2))]

/-- `E |X⁻|²`. -/
noncomputable def meanSqNeg (Pr : Measure Ω) (X : Ω → I → ℝ) : ℝ := ∑ i, ∫ ω, np (X ω i) ^ 2 ∂Pr

lemma meanSqNeg_nonneg (X : Ω → I → ℝ) : 0 ≤ meanSqNeg Pr X :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _

section Step

variable [IsProbabilityMeasure Pr] {b G : (I → ℝ) → I → ℝ} {L B δ κ κ₄ : ℝ} {ℱ : Filtration ℕ mΩ}
  {ζ : ℕ → Ω → I → ℝ} {X₀ : Ω → I → ℝ}

omit [IsProbabilityMeasure Pr] in
lemma memLp_np {X : Ω → ℝ} (hX : MemLp X 2 Pr) : MemLp (fun ω => np (X ω)) 2 Pr := by
  refine hX.mono (continuous_np.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact sq_le_sq.1 (np_sq_le _)

/-- The rate and the constant in the bound for the negative part. -/
noncomputable def negRate (n L κ : ℝ) : ℝ := 2 * L * n + L ^ 2 * κ

/-- See `negRate`. -/
noncomputable def negConst (n L B κ₄ : ℝ) : ℝ := B + 2 * n ^ 2 * L ^ 2 + L ^ 4 * κ₄ / 2

lemma negative_step (hc : Coefficients b G L B) (hq : QuasiPositive b)
    (hG : ∀ x i, |G x i| ≤ L * |x i|) (hζ : StepNoise Pr ℱ ζ δ κ κ₄) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδL : δ * L ≤ 1 / 2) (hκ : 0 ≤ κ) (hκ₄ : 0 ≤ κ₄)
    (hX₀ : ∀ i, Measurable[ℱ 0] fun ω => X₀ ω i) (hX₀2 : ∀ i, MemLp (fun ω => X₀ ω i) 2 Pr) (j : ℕ) :
    meanSqNeg Pr (euler b G δ ζ X₀ (j + 1)) ≤
      (1 + δ * negRate (Fintype.card I) L κ) * meanSqNeg Pr (euler b G δ ζ X₀ j) +
        δ ^ 2 * (negConst (Fintype.card I) L B κ₄ * (meanSq Pr (euler b G δ ζ X₀ j) + 1)) := by
  set X := euler b G δ ζ X₀ j with hXdef
  have hL := hc.L_nonneg
  have hB := hc.B_nonneg
  have hX2 := (euler_moment hc hζ hδ hδ1 hκ hX₀ hX₀2 j).1
  have hY2 := (euler_moment hc hζ hδ hδ1 hκ hX₀ hX₀2 (j + 1)).1
  have hXm := euler_measurable hc hζ hX₀ j
  have hXm' : ∀ i, Measurable fun ω => X ω i := fun i => (hXm i).mono (ℱ.le j) le_rfl
  have hbm : ∀ i, Measurable fun x => b x i := fun i =>
    (continuous_of_lipschitz hc.drift_lip i).measurable
  have hGm : ∀ i, Measurable fun x => G x i := fun i =>
    (continuous_of_lipschitz hc.noise_lip i).measurable
  have hb2 := memLp_of_growth hXm' hX2 hbm hc.drift_growth
  have hG2 := memLp_of_growth hXm' hX2 hGm hc.noise_growth
  have hbs := sum_integral_growth hXm' hX2 hbm hc.drift_growth
  have hn2 := fun i => memLp_np (hX2 i)
  set S : Ω → ℝ := fun ω => ∑ i, np (X ω i) with hS
  have hS2 : MemLp S 2 Pr := memLp_finsetSum _ fun i _ => hn2 i
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun i _ => np_nonneg _
  have hSsq : ∫ ω, S ω ^ 2 ∂Pr ≤ Fintype.card I * meanSqNeg Pr X := by
    rw [meanSqNeg, ← integral_finsetSum _ fun i _ => (hn2 i).integrable_sq, ← integral_const_mul]
    refine integral_mono hS2.integrable_sq
      ((integrable_finsetSum _ fun i _ => (hn2 i).integrable_sq).const_mul _) fun ω => ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => np (X ω i))
  have hneg : meanSqNeg Pr X ≤ meanSq Pr X :=
    Finset.sum_le_sum fun i _ => integral_mono (hn2 i).integrable_sq (hX2 i).integrable_sq
      fun ω => np_sq_le _
  -- the bound for one component
  have comp : ∀ i, ∫ ω, np (euler b G δ ζ X₀ (j + 1) ω i) ^ 2 ∂Pr ≤
      ∫ ω, np (X ω i) ^ 2 ∂Pr + 2 * δ * L * ∫ ω, np (X ω i) * S ω ∂Pr +
      δ ^ 2 * ∫ ω, b (X ω) i ^ 2 ∂Pr + 2 * δ ^ 2 * L ^ 2 * ∫ ω, S ω ^ 2 ∂Pr +
      L ^ 2 * (κ * δ) * ∫ ω, np (X ω i) ^ 2 ∂Pr +
      L ^ 4 / 2 * (κ₄ * δ ^ 2) * ∫ ω, X ω i ^ 2 ∂Pr := by
    intro i
    have hinc := hζ.incr j i
    set C : Ω → ℝ := fun ω => if X ω i < 0 then 2 * (X ω i + δ * b (X ω) i) * G (X ω) i else 0
      with hCdef
    have hCm : Measurable[ℱ j] C := by
      refine Measurable.ite ((hXm i) measurableSet_Iio) ?_ measurable_const
      exact (((hXm i).add (((hbm i).comp (measurable_pi_of hXm)).const_mul δ)).const_mul 2).mul
        ((hGm i).comp (measurable_pi_of hXm))
    have hCi : Integrable C Pr := by
      have h1 := (((hX2 i).add ((hb2 i).const_mul δ)).const_mul 2).integrable_mul (hG2 i)
      refine h1.mono (hCm.mono (ℱ.le j) le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [hCdef]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    have t1 := integral_mul_of_indep (ℱ.le j) hinc hCm hCi measurable_id hinc.int1
    have hnpm : Measurable[ℱ j] fun ω => L ^ 2 * np (X ω i) ^ 2 :=
      ((continuous_np.measurable.comp (hXm i)).pow_const 2).const_mul _
    have t2 := integral_mul_of_indep (ℱ.le j) hinc hnpm ((hn2 i).integrable_sq.const_mul _)
      (measurable_id.pow_const 2) hinc.int2
    have t3 := integral_mul_of_indep (ℱ.le j) hinc (g := fun ω => L ^ 4 / 2 * X ω i ^ 2)
      (((hXm i).pow_const 2).const_mul _) ((hX2 i).integrable_sq.const_mul _)
      (measurable_id.pow_const 4) hinc.int4
    simp only [id] at t1 t2 t3
    have j1 : Integrable (fun ω => np (X ω i) ^ 2) Pr := (hn2 i).integrable_sq
    have j2 : Integrable (fun ω => 2 * δ * L * (np (X ω i) * S ω)) Pr :=
      ((hn2 i).integrable_mul hS2).const_mul _
    have j3 : Integrable (fun ω => δ ^ 2 * b (X ω) i ^ 2) Pr :=
      (hb2 i).integrable_sq.const_mul (δ ^ 2)
    have j4 : Integrable (fun ω => 2 * δ ^ 2 * L ^ 2 * S ω ^ 2) Pr :=
      hS2.integrable_sq.const_mul (2 * δ ^ 2 * L ^ 2)
    calc _ ≤ ∫ ω, (np (X ω i) ^ 2 + 2 * δ * L * (np (X ω i) * S ω) + δ ^ 2 * b (X ω) i ^ 2 +
          2 * δ ^ 2 * L ^ 2 * S ω ^ 2 + L ^ 2 * np (X ω i) ^ 2 * ζ j ω i ^ 2 +
          L ^ 4 / 2 * X ω i ^ 2 * ζ j ω i ^ 4 + C ω * ζ j ω i) ∂Pr := by
          refine integral_mono (memLp_np (hY2 i)).integrable_sq
            ((((((j1.add j2).add j3).add j4).add t2.1).add t3.1).add t1.1) fun ω => ?_
          exact np_step hδ hL (hS0 ω) hδL (drift_lower_bound hL hc.drift_lip hq (X ω) i)
            (hG (X ω) i)
      _ = ∫ ω, np (X ω i) ^ 2 ∂Pr + 2 * δ * L * ∫ ω, np (X ω i) * S ω ∂Pr +
          δ ^ 2 * ∫ ω, b (X ω) i ^ 2 ∂Pr + 2 * δ ^ 2 * L ^ 2 * ∫ ω, S ω ^ 2 ∂Pr +
          (L ^ 2 * ∫ ω, np (X ω i) ^ 2 ∂Pr) * ∫ ω, ζ j ω i ^ 2 ∂Pr +
          (L ^ 4 / 2 * ∫ ω, X ω i ^ 2 ∂Pr) * ∫ ω, ζ j ω i ^ 4 ∂Pr := by
          have k2 : Integrable (fun ω => np (X ω i) ^ 2 + 2 * δ * L * (np (X ω i) * S ω)) Pr :=
            j1.add j2
          have k3 : Integrable (fun ω => np (X ω i) ^ 2 + 2 * δ * L * (np (X ω i) * S ω) +
              δ ^ 2 * b (X ω) i ^ 2) Pr := k2.add j3
          have k4 : Integrable (fun ω => np (X ω i) ^ 2 + 2 * δ * L * (np (X ω i) * S ω) +
              δ ^ 2 * b (X ω) i ^ 2 + 2 * δ ^ 2 * L ^ 2 * S ω ^ 2) Pr := k3.add j4
          have k5 : Integrable (fun ω => np (X ω i) ^ 2 + 2 * δ * L * (np (X ω i) * S ω) +
              δ ^ 2 * b (X ω) i ^ 2 + 2 * δ ^ 2 * L ^ 2 * S ω ^ 2 +
              L ^ 2 * np (X ω i) ^ 2 * ζ j ω i ^ 2) Pr := k4.add t2.1
          have k6 : Integrable (fun ω => np (X ω i) ^ 2 + 2 * δ * L * (np (X ω i) * S ω) +
              δ ^ 2 * b (X ω) i ^ 2 + 2 * δ ^ 2 * L ^ 2 * S ω ^ 2 +
              L ^ 2 * np (X ω i) ^ 2 * ζ j ω i ^ 2 + L ^ 4 / 2 * X ω i ^ 2 * ζ j ω i ^ 4) Pr :=
            k5.add t3.1
          rw [integral_add k6 t1.1, integral_add k5 t3.1, integral_add k4 t2.1, integral_add k3 j4,
            integral_add k2 j3, integral_add j1 j2, t1.2, t2.2, t3.2, hinc.mean, mul_zero, add_zero]
          simp only [integral_const_mul]
      _ ≤ _ := by
          have q1 : 0 ≤ ∫ ω, np (X ω i) ^ 2 ∂Pr := integral_nonneg fun ω => sq_nonneg _
          have q2 : 0 ≤ ∫ ω, X ω i ^ 2 ∂Pr := integral_nonneg fun ω => sq_nonneg _
          have r1 : (L ^ 2 * ∫ ω, np (X ω i) ^ 2 ∂Pr) * ∫ ω, ζ j ω i ^ 2 ∂Pr ≤
              L ^ 2 * (κ * δ) * ∫ ω, np (X ω i) ^ 2 ∂Pr := by
            calc _ ≤ (L ^ 2 * ∫ ω, np (X ω i) ^ 2 ∂Pr) * (κ * δ) := by gcongr; exact hinc.sq
              _ = _ := by ring
          have r2 : (L ^ 4 / 2 * ∫ ω, X ω i ^ 2 ∂Pr) * ∫ ω, ζ j ω i ^ 4 ∂Pr ≤
              L ^ 4 / 2 * (κ₄ * δ ^ 2) * ∫ ω, X ω i ^ 2 ∂Pr := by
            calc _ ≤ (L ^ 4 / 2 * ∫ ω, X ω i ^ 2 ∂Pr) * (κ₄ * δ ^ 2) := by
                  gcongr; exact hinc.fourth
              _ = _ := by ring
          linarith
  have hcross : ∑ i, ∫ ω, np (X ω i) * S ω ∂Pr = ∫ ω, S ω ^ 2 ∂Pr := by
    have hi : ∀ i, Integrable (fun ω => np (X ω i) * S ω) Pr := fun i =>
      (hn2 i).integrable_mul hS2
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← Finset.sum_mul, sq]
  set n : ℝ := ((Fintype.card I : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set φ := meanSqNeg Pr X with hφ
  set M := meanSq Pr X with hM
  have hφ0 : 0 ≤ φ := meanSqNeg_nonneg X
  have hM0 : 0 ≤ M := meanSq_nonneg X
  have hsum : meanSqNeg Pr (euler b G δ ζ X₀ (j + 1)) ≤
      φ + 2 * δ * L * ∫ ω, S ω ^ 2 ∂Pr + δ ^ 2 * ∑ i, ∫ ω, b (X ω) i ^ 2 ∂Pr +
      n * (2 * δ ^ 2 * L ^ 2 * ∫ ω, S ω ^ 2 ∂Pr) + L ^ 2 * (κ * δ) * φ +
      L ^ 4 / 2 * (κ₄ * δ ^ 2) * M := by
    refine (Finset.sum_le_sum fun i _ => comp i).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hcross, hφ, hM, meanSqNeg, meanSq]
    ring
  have hSM : ∫ ω, S ω ^ 2 ∂Pr ≤ n * M := hSsq.trans (by gcongr)
  have s1 : 2 * δ * L * ∫ ω, S ω ^ 2 ∂Pr ≤ 2 * δ * L * (n * φ) := by gcongr
  have s2 : δ ^ 2 * ∑ i, ∫ ω, b (X ω) i ^ 2 ∂Pr ≤ δ ^ 2 * (B * (1 + M)) := by gcongr
  have s3 : n * (2 * δ ^ 2 * L ^ 2 * ∫ ω, S ω ^ 2 ∂Pr) ≤ n * (2 * δ ^ 2 * L ^ 2 * (n * M)) := by
    gcongr
  have s4 : 0 ≤ δ ^ 2 * (2 * n ^ 2 * L ^ 2 + L ^ 4 * κ₄ / 2) := by positivity
  unfold negRate negConst
  nlinarith

/-- **The negative part of the Euler scheme.**  If the drift is quasi-positive and
`|G_i(x)| ≤ L |x_i|`, then for steps `δ ≤ 1` with `δ L ≤ 1/2` and `N δ ≤ T`
`E |X_N⁻|² ≤ e^{aT} (E |X_0⁻|² + T δ c e^{a'T} (E |X_0|² + 1))` with explicit `a`, `a'`, `c`. -/
theorem euler_negative_part (hc : Coefficients b G L B) (hq : QuasiPositive b)
    (hG : ∀ x i, |G x i| ≤ L * |x i|) (hζ : StepNoise Pr ℱ ζ δ κ κ₄) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδL : δ * L ≤ 1 / 2) (hκ : 0 ≤ κ) (hκ₄ : 0 ≤ κ₄)
    (hX₀ : ∀ i, Measurable[ℱ 0] fun ω => X₀ ω i) (hX₀2 : ∀ i, MemLp (fun ω => X₀ ω i) 2 Pr)
    {N : ℕ} {T : ℝ} (hN : N * δ ≤ T) :
    meanSqNeg Pr (euler b G δ ζ X₀ N) ≤
      Real.exp (negRate (Fintype.card I) L κ * T) * (meanSqNeg Pr X₀ + T * δ *
        (negConst (Fintype.card I) L B κ₄ *
          (Real.exp ((1 + 2 * B + κ * B) * T) * (meanSq Pr X₀ + 1)))) := by
  have hL := hc.L_nonneg
  have hB := hc.B_nonneg
  have hm0 := meanSq_nonneg (Pr := Pr) X₀
  have hC : 0 ≤ negConst (Fintype.card I) L B κ₄ := by unfold negConst; positivity
  have h := recursion_bound (d := fun j => meanSqNeg Pr (euler b G δ ζ X₀ j))
    (a := negRate (Fintype.card I) L κ)
    (c := negConst (Fintype.card I) L B κ₄ *
      (Real.exp ((1 + 2 * B + κ * B) * T) * (meanSq Pr X₀ + 1)))
    (by unfold negRate; positivity) (by positivity) hδ hN (fun j hj => ?_) (meanSqNeg_nonneg _) N
    le_rfl
  · simpa [euler] using h
  · refine (negative_step hc hq hG hζ hδ hδ1 hδL hκ hκ₄ hX₀ hX₀2 j).trans ?_
    gcongr
    refine (euler_moment hc hζ hδ hδ1 hκ hX₀ hX₀2 j).2.trans ?_
    gcongr
    refine one_add_pow_le_exp (by positivity) hδ (le_trans ?_ hN)
    gcongr

end Step

/-! ### Limits of the scheme -/

section Limit

variable [IsProbabilityMeasure Pr] {b G : (I → ℝ) → I → ℝ} {L B κ κ₄ T : ℝ}
  {X₀ : Ω → I → ℝ}

/-- For nonnegative initial data the mean square of the negative part tends to zero with the step
size.  The noise may depend on the step size in an arbitrary way. -/
theorem euler_negative_part_tendsto (hc : Coefficients b G L B) (hq : QuasiPositive b)
    (hG : ∀ x i, |G x i| ≤ L * |x i|) (hκ : 0 ≤ κ) (hκ₄ : 0 ≤ κ₄)
    {δ : ℕ → ℝ} {N : ℕ → ℕ} {ℱ : ℕ → Filtration ℕ mΩ} {ζ : ℕ → ℕ → Ω → I → ℝ}
    (hζ : ∀ n, StepNoise Pr (ℱ n) (ζ n) (δ n) κ κ₄) (hδ : ∀ n, 0 ≤ δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hN : ∀ n, N n * δ n ≤ T)
    (hX₀ : ∀ n i, Measurable[ℱ n 0] fun ω => X₀ ω i) (hX₀2 : ∀ i, MemLp (fun ω => X₀ ω i) 2 Pr)
    (hpos : ∀ᵐ ω ∂Pr, ∀ i, 0 ≤ X₀ ω i) :
    Tendsto (fun n => meanSqNeg Pr (euler b G (δ n) (ζ n) X₀ (N n))) atTop (𝓝 0) := by
  have h0 : meanSqNeg Pr X₀ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_congr_ae (g := fun _ => 0), integral_zero]
    filter_upwards [hpos] with ω hω
    simp [np_of_nonneg (hω i)]
  set D := negConst (Fintype.card I) L B κ₄ *
    (Real.exp ((1 + 2 * B + κ * B) * T) * (meanSq Pr X₀ + 1)) with hD
  have hlim : Tendsto (fun n => Real.exp (negRate (Fintype.card I) L κ * T) * (0 + T * δ n * D))
      atTop (𝓝 0) := by
    have := ((hδ0.const_mul T).mul_const D).const_mul (Real.exp (negRate (Fintype.card I) L κ * T))
    simpa using this
  have e1 : ∀ᶠ n in atTop, δ n < 1 := hδ0.eventually (gt_mem_nhds one_pos)
  have e2 : ∀ᶠ n in atTop, δ n * L < 1 / 2 := by
    have := hδ0.mul_const L
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => meanSqNeg_nonneg _) ?_
  filter_upwards [e1, e2] with n h1 h2
  have := euler_negative_part hc hq hG (hζ n) (hδ n) h1.le h2.le hκ hκ₄ (hX₀ n) hX₀2 (hN n)
  rwa [h0] at this

/-- **Positivity of limits.**  Under the assumptions of `euler_negative_part_tendsto`, every mean
square limit of the schemes is almost surely nonnegative.  The existence of the limit is a
hypothesis. -/
theorem limit_nonneg (hc : Coefficients b G L B) (hq : QuasiPositive b)
    (hG : ∀ x i, |G x i| ≤ L * |x i|) (hκ : 0 ≤ κ) (hκ₄ : 0 ≤ κ₄)
    {δ : ℕ → ℝ} {N : ℕ → ℕ} {ℱ : ℕ → Filtration ℕ mΩ} {ζ : ℕ → ℕ → Ω → I → ℝ}
    (hζ : ∀ n, StepNoise Pr (ℱ n) (ζ n) (δ n) κ κ₄) (hδ : ∀ n, 0 ≤ δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hN : ∀ n, N n * δ n ≤ T)
    (hX₀ : ∀ n i, Measurable[ℱ n 0] fun ω => X₀ ω i) (hX₀2 : ∀ i, MemLp (fun ω => X₀ ω i) 2 Pr)
    (hpos : ∀ᵐ ω ∂Pr, ∀ i, 0 ≤ X₀ ω i) {X : Ω → I → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 Pr)
    (hlim : ∀ i, Tendsto (fun n => ∫ ω, (X ω i - euler b G (δ n) (ζ n) X₀ (N n) ω i) ^ 2 ∂Pr)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂Pr, ∀ i, 0 ≤ X ω i := by
  rw [ae_all_iff]
  intro i
  have hneg := euler_negative_part_tendsto hc hq hG hκ hκ₄ hζ hδ hδ0 hN hX₀ hX₀2 hpos
  have e1 : ∀ᶠ n in atTop, δ n < 1 := hδ0.eventually (gt_mem_nhds one_pos)
  have hle : ∀ᶠ n in atTop, ∫ ω, np (X ω i) ^ 2 ∂Pr ≤
      2 * meanSqNeg Pr (euler b G (δ n) (ζ n) X₀ (N n)) +
        2 * ∫ ω, (X ω i - euler b G (δ n) (ζ n) X₀ (N n) ω i) ^ 2 ∂Pr := by
    filter_upwards [e1] with n h1
    set Y := euler b G (δ n) (ζ n) X₀ (N n) with hY
    have hY2 := (euler_moment hc (hζ n) (hδ n) h1.le hκ (hX₀ n) hX₀2 (N n)).1
    have i1 : Integrable (fun ω => np (Y ω i) ^ 2) Pr := (memLp_np (hY2 i)).integrable_sq
    have i2 : Integrable (fun ω => (X ω i - Y ω i) ^ 2) Pr := ((hX i).sub (hY2 i)).integrable_sq
    have h2 : ∫ ω, np (Y ω i) ^ 2 ∂Pr ≤ meanSqNeg Pr Y :=
      Finset.single_le_sum (f := fun i => ∫ ω, np (Y ω i) ^ 2 ∂Pr)
        (fun i _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ i)
    calc _ ≤ ∫ ω, (2 * np (Y ω i) ^ 2 + 2 * (X ω i - Y ω i) ^ 2) ∂Pr := by
          refine integral_mono (memLp_np (hX i)).integrable_sq
            ((i1.const_mul 2).add (i2.const_mul 2)) fun ω => ?_
          have h3 : np (X ω i) ≤ np (Y ω i) + |X ω i - Y ω i| := by
            refine max_le ?_ (add_nonneg (np_nonneg _) (abs_nonneg _))
            have : -Y ω i ≤ np (Y ω i) := le_max_left _ _
            linarith [neg_le_abs (X ω i - Y ω i)]
          have h4 := np_nonneg (X ω i)
          have h5 : np (X ω i) ^ 2 ≤ (np (Y ω i) + |X ω i - Y ω i|) ^ 2 := by gcongr
          simp only
          nlinarith [sq_nonneg (np (Y ω i) - |X ω i - Y ω i|), sq_abs (X ω i - Y ω i)]
      _ = 2 * ∫ ω, np (Y ω i) ^ 2 ∂Pr + 2 * ∫ ω, (X ω i - Y ω i) ^ 2 ∂Pr := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by gcongr
  have hz : ∫ ω, np (X ω i) ^ 2 ∂Pr ≤ 0 := by
    refine ge_of_tendsto ?_ hle
    simpa using (hneg.const_mul 2).add ((hlim i).const_mul 2)
  have hz' : ∫ ω, np (X ω i) ^ 2 ∂Pr = 0 := le_antisymm hz (integral_nonneg fun ω => sq_nonneg _)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
    (memLp_np (hX i)).integrable_sq).1 hz'
  filter_upwards [h0] with ω hω
  have h1 : np (X ω i) = 0 := by simpa using hω
  have h2 : -X ω i ≤ np (X ω i) := le_max_left _ _
  linarith

end Limit

/-! ### Coloured Gaussian increments -/

section GaussianNoise

variable {J : Type*} [Fintype J]

/-- **Coloured Gaussian increments exist.**  For any finite colouring `c` there are a probability
space, a filtration and increments `ζ_j i = √δ ∑_n c n i γ_{j,n}` with independent standard Gaussian
variables which satisfy the assumptions `StepNoise`, with constants independent of `δ`. -/
theorem exists_stepNoise (c : J → I → ℝ) : ∃ κ κ₄ : ℝ, 0 ≤ κ ∧ 0 ≤ κ₄ ∧
    ∀ δ : ℝ, 0 ≤ δ → ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → J → ℝ)),
      StepNoise (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : J => gaussianReal 0 1) ℱ
        (fun j ω i => √δ * ∑ n, c n i * ω j n) δ κ κ₄ := by
  classical
  set ν : Measure (J → ℝ) := Measure.pi fun _ : J => gaussianReal 0 1 with hν
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  set Z : I → (J → ℝ) → ℝ := fun i x => ∑ n, c n i * x n with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => by fun_prop
  have hc : ∀ n, MemLp (fun x : J → ℝ => x n) 4 ν := fun n =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 4).comp_measurePreserving
      (measurePreserving_eval (fun _ : J => gaussianReal 0 1) n)
  have hZ4 : ∀ i, MemLp (Z i) 4 ν := fun i =>
    memLp_finsetSum _ fun n _ => (hc n).const_mul (c n i)
  have hZint4 : ∀ i, Integrable (fun x => Z i x ^ 4) ν := fun i => by
    have := (hZ4 i).integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact (by decide : Even 4).pow_abs _
  have hmean : ∀ i, ∫ x, Z i x ∂ν = 0 := fun i => by
    rw [hZ, integral_finsetSum _ fun n _ => ((hc n).integrable (by norm_num)).const_mul _]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [integral_const_mul]
    have h2 : ∫ x : J → ℝ, x n ∂ν = ∫ x, x ∂(gaussianReal 0 1) := by
      rw [← (measurePreserving_eval (fun _ : J => gaussianReal 0 1) n).map_eq,
        integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)]
    rw [h2, integral_id_gaussianReal, mul_zero]
  have hev : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → J → ℝ => ω j) P ν := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j
  have htr : ∀ (j : ℕ) (g : (J → ℝ) → ℝ), Measurable g → ∫ ω, g (ω j) ∂P = ∫ x, g x ∂ν := by
    intro j g hg
    rw [← (hev j).map_eq, integral_map (hev j).measurable.aemeasurable hg.aestronglyMeasurable]
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → J → ℝ) => ω j) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) fun _ => measurable_id
  refine ⟨∑ i, ∫ x, Z i x ^ 2 ∂ν, ∑ i, ∫ x, Z i x ^ 4 ∂ν,
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _,
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity, fun δ hδ => ?_⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → J → ℝ)) :=
    { seq := fun j => ⨆ k ∈ Set.Iio j, MeasurableSpace.comap (fun ω : ℕ → J → ℝ => ω k) inferInstance
      mono' := fun j j' h => iSup₂_mono' fun k hk => ⟨k, lt_of_lt_of_le hk h, le_rfl⟩
      le' := fun j => iSup₂_le fun k _ => (measurable_pi_apply k).comap_le }
  have hζm : ∀ j i, Measurable[MeasurableSpace.comap (fun ω : ℕ → J → ℝ => ω j) inferInstance]
      fun ω => √δ * ∑ n, c n i * ω j n := fun j i =>
    ((hZm i).comp (comap_measurable fun ω : ℕ → J → ℝ => ω j)).const_mul (√δ)
  refine ⟨ℱ, ⟨fun j i => ?_, fun j i => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact (hζm j i).mono (le_iSup₂_of_le j (Nat.lt_succ_self j) le_rfl) le_rfl
  · fun_prop
  · have h1 : Indep (⨆ k ∈ Set.Iio j, MeasurableSpace.comap (fun ω : ℕ → J → ℝ => ω k) inferInstance)
        (⨆ k ∈ ({j} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → J → ℝ => ω k) inferInstance) P :=
      indep_iSup_of_disjoint (fun k => (measurable_pi_apply k).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).1 hind) (by simp)
    refine indep_of_indep_of_le_right h1 ((hζm j i).comap_le.trans ?_)
    exact le_iSup₂_of_le j rfl le_rfl
  · have := ((hev j).integrable_comp_of_integrable (hZint4 i)).const_mul (√δ ^ 4)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp, hZ]; ring
  · rw [integral_const_mul]
    have := htr j (Z i) (hZm i)
    rw [show (∫ ω, ∑ n, c n i * ω j n ∂P) = ∫ x, Z i x ∂ν from this, hmean, mul_zero]
  · have := htr j (fun x => Z i x ^ 2) ((hZm i).pow_const 2)
    simp_rw [mul_pow, Real.sq_sqrt hδ]
    rw [integral_const_mul, show (∫ ω, (∑ n, c n i * ω j n) ^ 2 ∂P) = _ from this, mul_comm]
    gcongr
    exact Finset.single_le_sum (f := fun i => ∫ x, Z i x ^ 2 ∂ν)
      (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)
  · have := htr j (fun x => Z i x ^ 4) ((hZm i).pow_const 4)
    have h4 : √δ ^ 4 = δ ^ 2 := by
      rw [show √δ ^ 4 = (√δ ^ 2) ^ 2 by ring, Real.sq_sqrt hδ]
    simp_rw [mul_pow, h4]
    rw [integral_const_mul, show (∫ ω, (∑ n, c n i * ω j n) ^ 4 ∂P) = _ from this, mul_comm]
    gcongr
    exact Finset.single_le_sum (f := fun i => ∫ x, Z i x ^ 4 ∂ν)
      (fun i _ => integral_nonneg fun x => by positivity) (Finset.mem_univ i)

/-- One Euler step for `dX = X dW` leaves the half-line `[0, ∞)` with positive probability, for every
positive value and every positive step.  The bound of `euler_negative_part` therefore cannot be
replaced by positivity of the scheme. -/
theorem euler_step_leaves_cone {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    0 < gaussianReal 0 1 {z : ℝ | x + x * (√δ * z) < 0} := by
  have h1 : IsOpen {z : ℝ | x + x * (√δ * z) < 0} := isOpen_lt (by fun_prop) continuous_const
  have h2 : volume {z : ℝ | x + x * (√δ * z) < 0} ≠ 0 := by
    refine (h1.measure_pos volume ⟨-(2 / √δ), ?_⟩).ne'
    have : 0 < √δ := Real.sqrt_pos.2 hδ
    simp only [Set.mem_ofPred_eq]
    have e : √δ * -(2 / √δ) = -2 := by field_simp
    rw [e]; linarith
  exact pos_iff_ne_zero.2 fun h =>
    h2 (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)

end GaussianNoise

/-! ### Reaction–diffusion systems on finite graphs -/

section Graph

/-- The drift of a reaction–diffusion system on a finite graph with weights `a`. -/
def graphDrift (a : I → I → ℝ) (f : ℝ → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, a i j * (x j - x i) + f (x i)

/-- Nonnegative weights and `f 0 ≥ 0` make the drift quasi-positive. -/
theorem graphDrift_quasiPositive {a : I → I → ℝ} (ha : ∀ i j, 0 ≤ a i j) {f : ℝ → ℝ}
    (hf : 0 ≤ f 0) : QuasiPositive (graphDrift a f) := by
  intro x i hx hi
  unfold graphDrift
  rw [hi]
  refine add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) ?_) hf
  simpa using hx j

lemma graphDrift_lipschitz {a : I → I → ℝ} (ha : ∀ i j, 0 ≤ a i j) {f : ℝ → ℝ} {Lf : ℝ}
    (hLf : 0 ≤ Lf) (hf : ∀ u v, |f u - f v| ≤ Lf * |u - v|) (x y : I → ℝ) (i : I) :
    |graphDrift a f x i - graphDrift a f y i| ≤
      (2 * ∑ i, ∑ j, a i j + Lf) * ∑ j, |x j - y j| := by
  have hs : ∀ j, |x j - y j| ≤ ∑ j, |x j - y j| := fun j =>
    Finset.single_le_sum (f := fun j => |x j - y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  set D := ∑ j, |x j - y j| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h1 : graphDrift a f x i - graphDrift a f y i =
      ∑ j, a i j * ((x j - y j) - (x i - y i)) + (f (x i) - f (y i)) := by
    unfold graphDrift
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, a i j ≤ ∑ i, ∑ j, a i j :=
    Finset.single_le_sum (f := fun i => ∑ j, a i j)
      (fun i _ => Finset.sum_nonneg fun j _ => ha i j) (Finset.mem_univ i)
  rw [h1]
  calc _ ≤ ∑ j, a i j * (2 * D) + Lf * D := by
        refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ((hf _ _).trans (by gcongr; exact hs i)))
        rw [abs_mul, abs_of_nonneg (ha i j)]
        have := ha i j
        gcongr
        calc _ ≤ |x j - y j| + |x i - y i| := abs_sub _ _
          _ ≤ 2 * D := by linarith [hs i, hs j]
    _ = 2 * (∑ j, a i j) * D + Lf * D := by rw [← Finset.sum_mul]; ring
    _ ≤ 2 * (∑ i, ∑ j, a i j) * D + Lf * D := by gcongr
    _ = _ := by ring

/-- **Reaction–diffusion systems on a finite graph with multiplicative coloured noise.**  Let the
weights be nonnegative, `f` and `g` Lipschitz, `f 0 ≥ 0` and `g 0 = 0`.  Then every mean square limit
of the Euler schemes with nonnegative initial data is almost surely nonnegative. -/
theorem graph_limit_nonneg [IsProbabilityMeasure Pr] {a : I → I → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {f g : ℝ → ℝ} {Lf Lg κ κ₄ T : ℝ} (hLf : 0 ≤ Lf)
    (hf : ∀ u v, |f u - f v| ≤ Lf * |u - v|) (hg : ∀ u v, |g u - g v| ≤ Lg * |u - v|)
    (hf0 : 0 ≤ f 0) (hg0 : g 0 = 0) (hκ : 0 ≤ κ) (hκ₄ : 0 ≤ κ₄)
    {δ : ℕ → ℝ} {N : ℕ → ℕ} {ℱ : ℕ → Filtration ℕ mΩ} {ζ : ℕ → ℕ → Ω → I → ℝ}
    (hζ : ∀ n, StepNoise Pr (ℱ n) (ζ n) (δ n) κ κ₄) (hδ : ∀ n, 0 ≤ δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hN : ∀ n, N n * δ n ≤ T) {X₀ : Ω → I → ℝ}
    (hX₀ : ∀ n i, Measurable[ℱ n 0] fun ω => X₀ ω i) (hX₀2 : ∀ i, MemLp (fun ω => X₀ ω i) 2 Pr)
    (hpos : ∀ᵐ ω ∂Pr, ∀ i, 0 ≤ X₀ ω i) {X : Ω → I → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 Pr)
    (hlim : ∀ i, Tendsto (fun n => ∫ ω, (X ω i -
      euler (graphDrift a f) (fun x i => g (x i)) (δ n) (ζ n) X₀ (N n) ω i) ^ 2 ∂Pr) atTop (𝓝 0)) :
    ∀ᵐ ω ∂Pr, ∀ i, 0 ≤ X ω i := by
  set L₀ := 2 * ∑ i, ∑ j, a i j + Lf with hL₀
  have ha0 : 0 ≤ ∑ i, ∑ j, a i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j
  have hL₀0 : 0 ≤ L₀ := by positivity
  have hsum : ∀ x y : I → ℝ, 0 ≤ ∑ j, |x j - y j| := fun x y =>
    Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨B, hc⟩ := exists_coefficients (b := graphDrift a f) (G := fun x i => g (x i))
    (L := max L₀ Lg) (hL₀0.trans (le_max_left _ _))
    (fun x y i => (graphDrift_lipschitz ha hLf hf x y i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsum x y)))
    (fun x y i => (hg _ _).trans (mul_le_mul (le_max_right _ _)
      (Finset.single_le_sum (f := fun j => |x j - y j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)) (abs_nonneg _) (hL₀0.trans (le_max_left _ _))))
  refine limit_nonneg hc (graphDrift_quasiPositive ha hf0) (fun x i => ?_) hκ hκ₄ hζ hδ hδ0 hN hX₀
    hX₀2 hpos hX hlim
  have := hg (x i) 0
  rw [hg0, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- For symmetric nonnegative weights the graph Laplacian pairs with the negative part to a
*nonnegative* number, `u⁻ = max (-u) 0`; this is the sign which makes `|u⁻|²` decrease along
`u' = Au`. -/
theorem laplacian_pairing_nonneg {a : I → I → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (hsym : ∀ i j, a i j = a j i) (u : I → ℝ) :
    0 ≤ ∑ i, (∑ j, a i j * (u j - u i)) * np (u i) := by
  have hmono : ∀ s t : ℝ, 0 ≤ (s - t) * (np t - np s) := by
    intro s t
    rcases le_total s t with h | h
    · have : np t ≤ np s := max_le_max (by linarith) le_rfl
      nlinarith
    · have : np s ≤ np t := max_le_max (by linarith) le_rfl
      nlinarith
  have e1 : ∑ i, (∑ j, a i j * (u j - u i)) * np (u i) =
      ∑ i, ∑ j, a i j * (u j - u i) * np (u i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
  have e2 : ∑ i, ∑ j, a i j * (u j - u i) * np (u i) =
      ∑ i, ∑ j, a i j * (u i - u j) * np (u j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
  have e3 : 2 * ∑ i, ∑ j, a i j * (u j - u i) * np (u i) =
      ∑ i, ∑ j, a i j * ((u j - u i) * (np (u i) - np (u j))) := by
    rw [two_mul]
    nth_rewrite 2 [e2]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h : 0 ≤ ∑ i, ∑ j, a i j * ((u j - u i) * (np (u i) - np (u j))) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hmono _ _)
  rw [e1]
  linarith

/-- The opposite sign is false: for two points and `u = (-1, 0)` the pairing is positive. -/
theorem laplacian_pairing_pos :
    0 < ∑ i : Fin 2, (∑ j : Fin 2, (1 : ℝ) * ((![-1, 0] : Fin 2 → ℝ) j - (![-1, 0] : Fin 2 → ℝ) i)) *
      np ((![-1, 0] : Fin 2 → ℝ) i) := by
  simp [Fin.sum_univ_two, np]

end Graph

end WeakGammaColouredRiesz
