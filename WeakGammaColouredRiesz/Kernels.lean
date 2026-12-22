import WeakGammaColouredRiesz.WeakYoung

/-!
# Two kernels in weak Lebesgue spaces, and the necessity of the exponent relation

The kernel `‖x‖^{-d/r}` belongs to weak `L^r` but not to `L^r`; the heat kernel on space-time
belongs to weak `L^{(d+2)/d}`.  Testing with indicator functions of balls shows that the relation
`1/P + 1 = 1/p₁ + 1/p₂` is necessary for the convolution inequality on a finite-dimensional space.
-/

open MeasureTheory Set Metric Module
open scoped ENNReal

namespace WeakGammaColouredRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The measure of the unit ball. -/
noncomputable def unitVol : ℝ := (μ (ball 0 1)).toReal

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma unitVol_nonneg : 0 ≤ unitVol μ := ENNReal.toReal_nonneg

lemma unitVol_pos : 0 < unitVol μ :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne

lemma measure_ball_eq {R : ℝ} (hR : 0 < R) :
    μ (ball 0 R) = ENNReal.ofReal (unitVol μ * R ^ (finrank ℝ E : ℝ)) := by
  rw [Measure.addHaar_ball_of_pos μ 0 hR, mul_comm (unitVol μ), ENNReal.ofReal_mul (by positivity),
    unitVol, ENNReal.ofReal_toReal measure_ball_lt_top.ne, Real.rpow_natCast]

/-- The homogeneous kernel `‖x‖^{-d/r}`; for `r = d/(d-s)` this is `‖x‖^{s-d}`. -/
noncomputable def powerKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (x : E) :
    ℝ := ‖x‖ ^ (-((finrank ℝ E : ℝ) / r))

omit [FiniteDimensional ℝ E] in
@[fun_prop]
lemma measurable_powerKernel (r : ℝ) : Measurable (powerKernel E r) := by
  unfold powerKernel; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma powerKernel_nonneg (r : ℝ) (x : E) : 0 ≤ powerKernel E r x := by
  unfold powerKernel; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma powerKernel_superlevel {r t : ℝ} (hd : 0 < finrank ℝ E) (hr : 0 < r) (ht : 0 < t) :
    {x : E | ENNReal.ofReal t < ENNReal.ofReal (powerKernel E r x)} =
      ball 0 (t ^ (-(r / finrank ℝ E))) \ {0} := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  set a : ℝ := (finrank ℝ E : ℝ) / r with ha
  have ha0 : 0 < a := by positivity
  have hinv : r / finrank ℝ E = 1 / a := by rw [ha]; field_simp
  ext x
  simp only [mem_ofPred_eq, mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, powerKernel, ← ha, hinv]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow (neg_ne_zero.2 ha0.ne'), ht.le]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [hx, not_false_eq_true, and_true]
    constructor
    · intro h
      have h1 := Real.rpow_lt_rpow_of_neg ht h (z := -(1 / a)) (by simpa using ha0)
      rwa [← Real.rpow_mul hx'.le, show -a * -(1 / a) = 1 by field_simp, Real.rpow_one] at h1
    · intro h
      have h1 := Real.rpow_lt_rpow_of_neg hx' h (z := -a) (by linarith)
      rwa [← Real.rpow_mul ht.le, show -(1 / a) * -a = 1 by field_simp, Real.rpow_one] at h1

lemma measure_powerKernel_superlevel {r t : ℝ} (hd : 0 < finrank ℝ E) (hr : 0 < r) (ht : 0 < t) :
    μ {x : E | ENNReal.ofReal t < ENNReal.ofReal (powerKernel E r x)} =
      ENNReal.ofReal (unitVol μ * t ^ (-r)) := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  rw [powerKernel_superlevel hd hr ht, measure_sdiff_null (measure_singleton _),
    measure_ball_eq μ (by positivity), ← Real.rpow_mul ht.le]
  congr 3; field_simp

/-- The kernel `‖x‖^{-d/r}` belongs to weak `L^r`, with quasi-norm `μ(B(0,1))^{1/r}`. -/
theorem weakBound_powerKernel {r : ℝ} (hd : 0 < finrank ℝ E) (hr : 0 < r) :
    WeakBound μ r (unitVol μ ^ (1 / r)) (fun x => ENNReal.ofReal (powerKernel E r x)) := by
  intro t ht
  rw [measure_powerKernel_superlevel μ hd hr ht, Real.div_rpow (by have := unitVol_nonneg μ; positivity) ht.le,
    ← Real.rpow_mul (unitVol_nonneg μ), one_div_mul_cancel hr.ne', Real.rpow_one,
    Real.rpow_neg ht.le, div_eq_mul_inv]

/-- The kernel `‖x‖^{-d/r}` does not belong to `L^r`, so that the convolution inequality with a
strong norm of the kernel does not apply to it. -/
theorem powerKernel_not_strong {r : ℝ} (hd : 0 < finrank ℝ E) (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (powerKernel E r x) ^ r ∂μ = ⊤ := by
  rw [lintegral_rpow_eq_meas_lt (by fun_prop) hr]
  have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (r - 1)) *
      μ {x : E | ENNReal.ofReal t < ENNReal.ofReal (powerKernel E r x)} =
      ENNReal.ofReal (unitVol μ) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    have hu := unitVol_nonneg μ
    rw [measure_powerKernel_superlevel μ hd hr ht, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hu]
    congr 1
    rw [mul_left_comm, ← Real.rpow_add ht, show r - 1 + -r = -1 by ring, Real.rpow_neg_one]
  have h2 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ = ⊤ := by
    by_contra h
    refine not_integrableOn_Ioi_inv (a := (0 : ℝ)) ?_
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_).1 h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.2 (le_of_lt ht)
  rw [h1, h2, ENNReal.mul_top (by simpa using unitVol_pos μ), ENNReal.mul_top (by simpa using hr)]

/-! ### Necessity of the exponent relation -/

lemma exponents_eq_of_forall_le {a b k M : ℝ} (hk : 0 < k)
    (h : ∀ u : ℝ, 0 < u → k * u ^ a ≤ M * u ^ b) : a = b := by
  have hM : 0 < M := by
    have := h 1 one_pos
    simp only [Real.one_rpow, mul_one] at this; linarith
  by_contra hne
  have hc : a - b ≠ 0 := sub_ne_zero.2 hne
  have key : ∀ u : ℝ, 0 < u → u ^ (a - b) ≤ M / k := by
    intro u hu
    rw [Real.rpow_sub hu, div_le_div_iff₀ (by positivity) hk]
    linarith [h u hu]
  have := key ((2 * (M / k)) ^ (1 / (a - b))) (by positivity)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc, Real.rpow_one] at this
  have : 0 < M / k := by positivity
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma pconv_ball_ge (R : ℝ) {x : E} (hx : x ∈ ball (0 : E) (R / 2)) :
    μ (ball 0 (R / 2)) ≤
      pconv μ ((ball 0 R).indicator 1) ((ball 0 R).indicator 1) x := by
  rw [← lintegral_indicator_one measurableSet_ball]
  unfold pconv
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ ball (0 : E) (R / 2)
  · have h0 : 0 < R / 2 := pos_of_mem_ball hy
    have h1 : y ∈ ball (0 : E) R := ball_subset_ball (by linarith) hy
    have h2 : x - y ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff] at *
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < R := by linarith
    simp [hy, h1, h2]
  · simp [hy]

lemma weakBound_ball {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    WeakBound μ p ((unitVol μ * R ^ (finrank ℝ E : ℝ)) ^ (1 / p))
      ((ball (0 : E) R).indicator 1) := by
  intro t ht
  have hu := unitVol_nonneg μ
  rcases lt_or_ge t 1 with h | h
  · calc _ ≤ μ (ball 0 R) := by
          refine measure_mono fun x hx => ?_
          by_contra hcon
          simp [hcon] at hx
      _ ≤ _ := by
          rw [measure_ball_eq μ hR]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.div_rpow (by positivity) ht.le, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel hp.ne', Real.rpow_one]
          refine le_div_self (by positivity) (by positivity) (Real.rpow_le_one ht.le h.le hp.le)
  · have : {x : E | ENNReal.ofReal t < (ball (0 : E) R).indicator 1 x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      calc (ball (0 : E) R).indicator 1 x ≤ (1 : ℝ≥0∞) := by
            by_cases hx : x ∈ ball (0 : E) R <;> simp [hx]
        _ ≤ _ := by simpa using h
    rw [this]; simp

/-- If the convolution inequality holds on a finite-dimensional space with some constant, then the
exponents satisfy `1/P + 1 = 1/p₁ + 1/p₂`. -/
theorem weak_young_exponents_necessary (hd : 0 < finrank ℝ E) {p₁ p₂ P C : ℝ} (h₁ : 0 < p₁)
    (h₂ : 0 < p₂) (hP : 0 < P) (hC : 0 ≤ C)
    (h : ∀ (F V : E → ℝ≥0∞) (A : ℝ), Measurable F → Measurable V → 0 < A → WeakBound μ p₁ A F →
      ∫⁻ x, pconv μ F V x ^ P ∂μ ≤
        ENNReal.ofReal ((C * A) ^ P) * (∫⁻ y, V y ^ p₂ ∂μ) ^ (P / p₂)) :
    1 / P + 1 = 1 / p₁ + 1 / p₂ := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ) with hddef
  have hu := unitVol_pos μ
  set c := unitVol μ with hc
  have main : ∀ u : ℝ, 0 < u → (c / 2 ^ d) ^ (P + 1) * u ^ (P + 1) ≤
      C ^ P * c ^ (P / p₁ + P / p₂) * u ^ (P / p₁ + P / p₂) := by
    intro u hu0
    set R := u ^ (1 / d) with hR
    have hR0 : 0 < R := by positivity
    have hRd : R ^ d = u := by
      rw [hR, ← Real.rpow_mul hu0.le, one_div_mul_cancel hd'.ne', Real.rpow_one]
    have hm : Measurable ((ball (0 : E) R).indicator (1 : E → ℝ≥0∞)) :=
      measurable_one.indicator measurableSet_ball
    have h3 := h _ _ _ hm hm (by positivity) (weakBound_ball μ hR0 h₁)
    have hball : μ (ball (0 : E) R) = ENNReal.ofReal (c * u) := by
      rw [measure_ball_eq μ hR0, ← hddef, hRd]
    have hhalf : μ (ball (0 : E) (R / 2)) = ENNReal.ofReal (c / 2 ^ d * u) := by
      rw [measure_ball_eq μ (by positivity), ← hddef, Real.div_rpow hR0.le (by norm_num), hRd]
      congr 1; ring
    have hVint : ∫⁻ y, (ball (0 : E) R).indicator (1 : E → ℝ≥0∞) y ^ p₂ ∂μ =
        ENNReal.ofReal (c * u) := by
      rw [← hball, ← lintegral_indicator_one measurableSet_ball]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ ball (0 : E) R <;> simp [hy, h₂]
    have hlow : μ (ball (0 : E) (R / 2)) ^ P * μ (ball (0 : E) (R / 2)) ≤
        ∫⁻ x, pconv μ ((ball 0 R).indicator 1) ((ball 0 R).indicator 1) x ^ P ∂μ := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' measurableSet_ball fun x hx => ?_).trans
        (setLIntegral_le_lintegral _ _)
      gcongr
      exact pconv_ball_ge μ R hx
    have h4 := hlow.trans h3
    rw [hVint, hhalf, ← hddef, hRd, ENNReal.ofReal_rpow_of_nonneg (by positivity) hP.le,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    calc _ = (c / 2 ^ d * u) ^ P * (c / 2 ^ d * u) := by
          rw [← Real.mul_rpow (by positivity) hu0.le, Real.rpow_add (by positivity), Real.rpow_one]
      _ ≤ _ := h4
      _ = _ := by
          rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity), mul_assoc,
            ← Real.rpow_add (by positivity), show 1 / p₁ * P = P / p₁ by ring,
            Real.mul_rpow hu.le hu0.le, mul_assoc]
  have := exponents_eq_of_forall_le (by positivity) main
  field_simp at this ⊢
  linarith

/-! ### The heat kernel on space-time -/

/-- The heat kernel `(4πt)^{-d/2} exp(-‖x‖²/(4t))` for `t > 0`, extended by zero. -/
noncomputable def heatKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ℝ × E) : ℝ :=
  if 0 < z.1 then
    (4 * Real.pi * z.1) ^ (-((finrank ℝ E : ℝ) / 2)) * Real.exp (-(‖z.2‖ ^ 2 / (4 * z.1)))
  else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma heatKernel_nonneg (z : ℝ × E) : 0 ≤ heatKernel E z := by
  unfold heatKernel
  split_ifs with h
  · positivity
  · exact le_rfl

@[fun_prop]
lemma measurable_heatKernel : Measurable (heatKernel E) := by
  unfold heatKernel
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
    measurable_const

lemma rpow_le_mul_exp {m y : ℝ} (hm : 0 < m) (hy : 0 ≤ y) : y ^ m ≤ m ^ m * Real.exp y := by
  have h1 : y / m ≤ Real.exp (y / m) := by linarith [Real.add_one_le_exp (y / m)]
  have h2 := Real.rpow_le_rpow (by positivity) h1 hm.le
  rw [Real.div_rpow hy hm.le, ← Real.exp_mul, div_mul_cancel₀ _ hm.ne',
    div_le_iff₀ (by positivity)] at h2
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma heatKernel_superlevel {σ : ℝ} (hd : 0 < finrank ℝ E) (hσ : 0 < σ) :
    {z : ℝ × E | ENNReal.ofReal σ < ENNReal.ofReal (heatKernel E z)} ⊆
      Ioo 0 (σ ^ (-(2 / (finrank ℝ E : ℝ))) / (4 * Real.pi)) ×ˢ
        ball 0 (σ ^ (-(1 / (finrank ℝ E : ℝ))) * √((finrank ℝ E : ℝ) / (2 * Real.pi))) := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ) with hddef
  rintro ⟨t, x⟩ hz
  rw [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ.le, heatKernel] at hz
  simp only at hz
  split_ifs at hz with ht
  swap
  · linarith
  have hπ := Real.pi_pos
  rw [← hddef] at hz
  set m := d / 2 with hm
  have hm0 : 0 < m := by positivity
  set y := ‖x‖ ^ 2 / (4 * t) with hy
  have hy0 : 0 ≤ y := by positivity
  have hσm : σ ^ (1 / m) = σ ^ (2 / d) := by rw [hm]; congr 1; field_simp
  have hA : 0 < (4 * Real.pi * t) ^ m := by positivity
  rw [Real.rpow_neg (by positivity), Real.exp_neg] at hz
  -- `σ (4πt)^m e^y < 1`
  have h1 : σ * ((4 * Real.pi * t) ^ m * Real.exp y) < 1 := by
    rw [← mul_inv, lt_inv_comm₀ hσ (by positivity)] at hz
    calc _ < σ * σ⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hσ.ne'
  have root : ∀ v : ℝ, 0 ≤ v → σ * v ^ m < 1 → σ ^ (2 / d) * v < 1 := by
    intro v hv h
    have := Real.rpow_lt_rpow (by positivity) h (z := 1 / m) (by positivity)
    rwa [Real.one_rpow, Real.mul_rpow hσ.le (by positivity), ← Real.rpow_mul hv,
      mul_one_div_cancel hm0.ne', Real.rpow_one, hσm] at this
  have ht1 : σ ^ (2 / d) * (4 * Real.pi * t) < 1 := by
    refine root _ (by positivity) (lt_of_le_of_lt ?_ h1)
    gcongr
    exact le_mul_of_one_le_right hA.le (Real.one_le_exp hy0)
  have hx1 : σ ^ (2 / d) * (4 * Real.pi * t * (y / m)) < 1 := by
    refine root _ (by positivity) (lt_of_le_of_lt ?_ h1)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hy0 hm0.le]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith [rpow_le_mul_exp hm0 hy0]
  have hs : 0 < σ ^ (2 / d) := by positivity
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · simp only
    rw [Real.rpow_neg hσ.le, lt_div_iff₀ (by positivity), lt_inv_comm₀ (by positivity) hs,
      ← one_div, lt_div_iff₀ (by positivity)]
    linarith
  · simp only [mem_ball_zero_iff]
    have hsq : ‖x‖ ^ 2 < (σ ^ (-(1 / d)) * √(d / (2 * Real.pi))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (σ ^ (-(1 / d))) 2,
        ← Real.rpow_mul hσ.le, show -(1 / d) * ((2 : ℕ) : ℝ) = -(2 / d) by push_cast; ring,
        Real.rpow_neg hσ.le, inv_mul_eq_div, lt_div_iff₀ hs, lt_div_iff₀ (by positivity)]
      have : 4 * Real.pi * t * (y / m) = ‖x‖ ^ 2 * (2 * Real.pi) / d := by
        rw [hy, hm]; field_simp
      rw [this, ← mul_div_assoc, div_lt_one hd'] at hx1
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- A bound for the weak quasi-norm of the heat kernel. -/
noncomputable def heatConst : ℝ :=
  (unitVol μ / (4 * Real.pi) * √((finrank ℝ E : ℝ) / (2 * Real.pi)) ^ (finrank ℝ E : ℝ)) ^
    ((finrank ℝ E : ℝ) / (finrank ℝ E + 2))

lemma heatConst_pos (hd : 0 < finrank ℝ E) : 0 < heatConst μ := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have := unitVol_pos μ
  unfold heatConst; positivity

/-- The heat kernel on `ℝ × E` belongs to weak `L^{(d+2)/d}`. -/
theorem weakBound_heatKernel (hd : 0 < finrank ℝ E) :
    WeakBound ((volume : Measure ℝ).prod μ) (((finrank ℝ E : ℝ) + 2) / finrank ℝ E)
      (heatConst μ) (fun z => ENNReal.ofReal (heatKernel E z)) := by
  intro σ hσ
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have hu := unitVol_pos μ
  have hK := heatConst_pos μ hd
  refine (measure_mono (heatKernel_superlevel hd hσ)).trans ?_
  rw [Measure.prod_prod, Real.volume_Ioo, sub_zero, measure_ball_eq μ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  rw [Real.div_rpow hK.le hσ.le, heatConst]
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ) with hddef
  rw [← Real.rpow_mul (by positivity), show d / (d + 2) * ((d + 2) / d) = 1 by field_simp,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hσ.le,
    show -(1 / d) * d = -1 by field_simp, show (d + 2) / d = 2 / d + 1 by field_simp; ring,
    Real.rpow_add hσ, Real.rpow_neg hσ.le, Real.rpow_neg_one, Real.rpow_one]
  field_simp

end WeakGammaColouredRiesz
