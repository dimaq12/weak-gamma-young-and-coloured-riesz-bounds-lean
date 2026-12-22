import WeakGammaColouredRiesz.GaussianSeries

/-!
# Coloured Gaussian series

For an orthonormal system with `|f_i| ≤ w_i` the coefficients of a function in `L^p`, `1 < p < 2`,
satisfy a Hausdorff–Young inequality with respect to the weights `w_i²`.  Together with Hölder's
inequality and the convolution inequality it gives the bound of Agresti, Germ and Veraar for
coloured series, the colouring being measured in `ℓ^ζ` with the weights `w_i²`.  Functions
concentrated on small balls show that the exponent relations are necessary, and that the term
`-1/ζ` is lost when the weights are omitted.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

namespace WeakGammaColouredRiesz

section HausdorffYoung

variable {G ι : Type*} [MeasurableSpace G] {μ : Measure G}

lemma le_rpow_mul_rpow {v l p : ℝ} (hl : 0 < l) (hp : 1 ≤ p) (hv : l ≤ v) :
    v ≤ l ^ (1 - p) * v ^ p := by
  have hv0 : 0 < v := hl.trans_le hv
  calc v = v ^ (1 - p) * v ^ p := by
        rw [← Real.rpow_add hv0, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := by
        gcongr ?_ * _
        exact Real.rpow_le_rpow_of_nonpos hl hv (by linarith)

lemma sq_le_rpow_mul_rpow {v l p : ℝ} (hv0 : 0 ≤ v) (hp0 : 0 < p) (hp : p ≤ 2) (hv : v ≤ l) :
    v ^ (2 : ℝ) ≤ l ^ (2 - p) * v ^ p := by
  rcases eq_or_lt_of_le hv0 with rfl | h
  · rw [Real.zero_rpow (by norm_num), Real.zero_rpow hp0.ne', mul_zero]
  calc v ^ (2 : ℝ) = v ^ (2 - p) * v ^ p := by rw [← Real.rpow_add h, sub_add_cancel]
    _ ≤ _ := by gcongr

/-- The distribution of the normalised coefficients, with respect to the weights `w_i²`, is
controlled by the part of `k` below the level `(t/(2j))^{-1/(p-1)}`. -/
lemma coefficient_distribution {f : ι → Lp ℝ 2 μ} (hf : Orthonormal ℝ f) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hfw : ∀ i, ∀ᵐ y ∂μ, |f i y| ≤ w i) {k : G → ℝ} (hk : Measurable k)
    {p j t l : ℝ} (hp : 1 < p) (hp2 : p < 2) (hj : 0 < j) (ht : 0 < t)
    (hkj : ∫⁻ y, ‖k y‖ₑ ^ p ∂μ ≤ ENNReal.ofReal j) (hl : l = (t / (2 * j)) ^ (-(1 / (p - 1))))
    (s : Finset ι) :
    ∑ i ∈ s, {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal (|∫ y, k y * f i y ∂μ| / w i)}.indicator
        (fun _ => ENNReal.ofReal (w i ^ 2)) t ≤
      ENNReal.ofReal (4 / t ^ 2) * ∫⁻ y in {y | |k y| ≤ l}, ‖k y‖ₑ ^ (2 : ℝ) ∂μ := by
  have hp1 : 0 < p - 1 := by linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hlj : l ^ (1 - p) * j = t / 2 := by
    rw [hl, ← Real.rpow_mul (by positivity), show -(1 / (p - 1)) * (1 - p) = 1 by
      field_simp; ring, Real.rpow_one]
    field_simp
  have hms : MeasurableSet {y | |k y| ≤ l} := measurableSet_le (by fun_prop) measurable_const
  set kl := {y | |k y| ≤ l}.indicator k with hkl
  set kh := {y | |k y| ≤ l}ᶜ.indicator k with hkh
  have mkl : Measurable kl := hk.indicator hms
  have mkh : Measurable kh := hk.indicator hms.compl
  have hsum : ∀ y, k y = kl y + kh y := fun y => by
    by_cases hy : |k y| ≤ l <;> simp [hkl, hkh, hy]
  -- the large part is integrable
  have ih : ∫⁻ y, ‖kh y‖ₑ ∂μ ≤ ENNReal.ofReal (t / 2) := by
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (l ^ (1 - p)) * ‖k y‖ₑ ^ p ∂μ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : |k y| ≤ l
          · simp [hkh, hy]
          · have h1 : kh y = k y := by simp [hkh, hy]
            rw [h1, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              (by linarith), ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (le_rpow_mul_rpow hl0 hp.le (not_le.1 hy).le)
      _ ≤ ENNReal.ofReal (l ^ (1 - p)) * ENNReal.ofReal j := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), hlj]
  have inth : Integrable kh μ :=
    ⟨mkh.aestronglyMeasurable, lt_of_le_of_lt ih ENNReal.ofReal_lt_top⟩
  -- the small part is square integrable
  have il : ∫⁻ y, ‖kl y‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ y in {y | |k y| ≤ l}, ‖k y‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_indicator hms]
    refine lintegral_congr fun y => ?_
    by_cases hy : |k y| ≤ l <;> simp [hkl, hy]
  have il2 : ∫⁻ y, ‖kl y‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (l ^ (2 - p)) * ENNReal.ofReal j)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (l ^ (2 - p)) * ‖k y‖ₑ ^ p ∂μ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : |k y| ≤ l
          · have h1 : kl y = k y := by simp [hkl, hy]
            rw [h1, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              (by linarith), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              (sq_le_rpow_mul_rpow (abs_nonneg _) (by linarith) hp2.le hy)
          · simp [hkl, hy]
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
  have mem2 : MemLp kl 2 μ := memLp_two_of_lintegral mkl il2
  have hterm : ∀ i, t < |∫ y, k y * f i y ∂μ| / w i →
      w i ^ 2 ≤ 4 / t ^ 2 * (∫ y, kl y * f i y ∂μ) ^ 2 := by
    intro i hi
    have i1 : Integrable (fun y => kh y * f i y) μ :=
      inth.mul_bdd (c := w i) (Lp.aestronglyMeasurable (f i)) (by simpa using hfw i)
    have i2 : Integrable (fun y => kl y * f i y) μ := mem2.integrable_mul (Lp.memLp (f i))
    have e1 : ∫ y, k y * f i y ∂μ = ∫ y, kl y * f i y ∂μ + ∫ y, kh y * f i y ∂μ := by
      rw [← integral_add i2 i1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hsum y]; ring
    have e2 : |∫ y, kh y * f i y ∂μ| ≤ t / 2 * w i := by
      calc _ ≤ ∫ y, ‖kh y‖ * w i ∂μ := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le (inth.norm.mul_const _) ?_
            filter_upwards [hfw i] with y hy
            rw [norm_mul]
            gcongr
            simpa using hy
        _ = (∫ y, ‖kh y‖ ∂μ) * w i := integral_mul_const _ _
        _ ≤ _ := by
            have := (hw i).le
            gcongr
            rw [integral_norm_eq_lintegral_eNorm mkh.aestronglyMeasurable]
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) ih
    rw [lt_div_iff₀ (hw i), e1] at hi
    have e3 := abs_add_le (∫ y, kl y * f i y ∂μ) (∫ y, kh y * f i y ∂μ)
    have e4 : t * w i / 2 ≤ |∫ y, kl y * f i y ∂μ| := by linarith
    have hwi := hw i
    have e5 : (t * w i / 2) ^ 2 ≤ (∫ y, kl y * f i y ∂μ) ^ 2 := by
      rw [← sq_abs (∫ y, kl y * f i y ∂μ)]
      gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ ∑ i ∈ s, ENNReal.ofReal (4 / t ^ 2) *
        ENNReal.ofReal ((∫ y, kl y * f i y ∂μ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : t < |∫ y, k y * f i y ∂μ| / w i
        · refine (indicator_le_self _ _ _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hterm i hi)
        · rw [indicator_of_notMem]
          · exact zero_le
          · simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
            exact hi
    _ = ENNReal.ofReal (4 / t ^ 2) *
        ENNReal.ofReal (∑ i ∈ s, (∫ y, kl y * f i y ∂μ) ^ 2) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    _ ≤ _ := by
        rw [← il]
        gcongr
        exact bessel hf mkl s

/-- **A Hausdorff–Young inequality with weights** for an orthonormal family with `|f_i| ≤ w_i`:
if `1 < p < 2`, `p' = p/(p-1)` and `∫ |k|^p ≤ j`, then
`∑ w_i² (|∫ k f_i| / w_i)^{p'} ≤ 2^{p'} p'/(p'-2) j^{p'-1}`. -/
theorem weighted_hausdorff_young [SFinite μ] {f : ι → Lp ℝ 2 μ} (hf : Orthonormal ℝ f) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hfw : ∀ i, ∀ᵐ y ∂μ, |f i y| ≤ w i) {k : G → ℝ} (hk : Measurable k)
    {p p' j : ℝ} (hp : 1 < p) (hp2 : p < 2) (hp' : p' = p / (p - 1)) (hj : 0 < j)
    (hkj : ∫⁻ y, ‖k y‖ₑ ^ p ∂μ ≤ ENNReal.ofReal j) (s : Finset ι) :
    ∑ i ∈ s, w i ^ 2 * (|∫ y, k y * f i y ∂μ| / w i) ^ p' ≤
      2 ^ p' * (p' / (p' - 2)) * j ^ (p' - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp'2 : 0 < p' - 2 := by
    rw [hp', sub_pos, lt_div_iff₀ hp1]; linarith
  have hp'0 : 0 < p' := by linarith
  set c : ι → ℝ := fun i => |∫ y, k y * f i y ∂μ| / w i with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => div_nonneg (abs_nonneg _) (hw i).le
  set lv : ℝ → ℝ := fun t => (t / (2 * j)) ^ (-(1 / (p - 1))) with hlv
  have hlvm : Measurable lv := by fun_prop
  -- the integral in the level variable
  have inner : ∀ v : ℝ, 0 ≤ v → ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | v ≤ lv t}.indicator
      (fun t => ENNReal.ofReal (4 * t ^ (p' - 3)) * ENNReal.ofReal v ^ (2 : ℝ)) t ≤
      ENNReal.ofReal (2 ^ p' / (p' - 2) * j ^ (p' - 2)) * ENNReal.ofReal v ^ p := by
    intro v hv
    rcases eq_or_lt_of_le hv with rfl | hv0
    · refine le_trans (le_of_eq ?_) (zero_le)
      rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
      refine lintegral_congr fun t => ?_
      simp
    set b := 2 * j * v ^ (-(p - 1)) with hb
    have hb0 : 0 < b := by positivity
    have hset : ∀ t ∈ Ioi (0 : ℝ), {t : ℝ | v ≤ lv t}.indicator
        (fun t => ENNReal.ofReal (4 * t ^ (p' - 3)) * ENNReal.ofReal v ^ (2 : ℝ)) t =
        (Ioc 0 b).indicator
        (fun t => ENNReal.ofReal 4 * ENNReal.ofReal v ^ (2 : ℝ) *
          ENNReal.ofReal (t ^ (p' - 2 - 1))) t := by
      intro t ht
      have ht : 0 < t := ht
      have hiff : v ≤ lv t ↔ t ≤ b := by
        have hx : 0 < t / (2 * j) := by positivity
        have e1 : lv t = ((t / (2 * j)) ^ (1 / (p - 1)))⁻¹ := by
          rw [hlv]; exact Real.rpow_neg hx.le _
        rw [e1, le_inv_comm₀ hv0 (by positivity), hb, Real.rpow_neg hv0.le,
          ← Real.inv_rpow hv0.le, ← div_le_iff₀' (by positivity)]
        constructor
        · intro h
          have := Real.rpow_le_rpow (by positivity) h hp1.le
          rwa [← Real.rpow_mul hx.le, one_div_mul_cancel hp1.ne', Real.rpow_one] at this
        · intro h
          have := Real.rpow_le_rpow hx.le h (by positivity : 0 ≤ 1 / (p - 1))
          rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp1.ne', Real.rpow_one] at this
      by_cases h : t ≤ b
      · rw [indicator_of_mem (show t ∈ {t : ℝ | v ≤ lv t} from hiff.2 h),
          indicator_of_mem (show t ∈ Ioc 0 b from ⟨ht, h⟩), ENNReal.ofReal_mul (by norm_num),
          show p' - 2 - 1 = p' - 3 by ring]
        ring
      · rw [indicator_of_notMem (show t ∉ {t : ℝ | v ≤ lv t} from fun h' => h (hiff.1 h')),
          indicator_of_notMem (show t ∉ Ioc 0 b from fun h' => h h'.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
      lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow hp'2 hb0.le,
      ENNReal.ofReal_rpow_of_nonneg hv (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hv (by linarith), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    have h2 : (2 : ℝ) ^ p' = 4 * 2 ^ (p' - 2) := by
      rw [Real.rpow_sub two_pos]; norm_num; ring
    have h3 : v ^ p = v ^ (2 : ℝ) * v ^ (-(p - 1) * (p' - 2)) := by
      rw [← Real.rpow_add hv0]; congr 1; rw [hp']; field_simp; ring
    rw [hb, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hj.le,
      ← Real.rpow_mul hv0.le, h2, h3]
    ring
  have hjm : Measurable fun z : ℝ × G => {t : ℝ | |k z.2| ≤ lv t}.indicator
      (fun t => ENNReal.ofReal (4 * t ^ (p' - 3)) * ENNReal.ofReal |k z.2| ^ (2 : ℝ)) z.1 := by
    have hS : MeasurableSet {z : ℝ × G | |k z.2| ≤ lv z.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact Measurable.indicator (f := fun z : ℝ × G =>
      ENNReal.ofReal (4 * z.1 ^ (p' - 3)) * ENNReal.ofReal |k z.2| ^ (2 : ℝ)) (by fun_prop) hS
  have main : ENNReal.ofReal (∑ i ∈ s, w i ^ 2 * c i ^ p') ≤
      ENNReal.ofReal (2 ^ p' * (p' / (p' - 2)) * j ^ (p' - 1)) := by
    have e1 : ∀ i, ENNReal.ofReal (w i ^ 2 * c i ^ p') = ENNReal.ofReal p' *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p' - 1)) *
          {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal (c i)}.indicator
            (fun _ => ENNReal.ofReal (w i ^ 2)) t := by
      intro i
      have h1 := lintegral_below_rpow hp'0 (ENNReal.ofReal (c i))
      rw [← setLIntegral_below] at h1
      have h2 : ∀ t : ℝ, ENNReal.ofReal (t ^ (p' - 1)) *
          {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal (c i)}.indicator
            (fun _ => ENNReal.ofReal (w i ^ 2)) t = ENNReal.ofReal (w i ^ 2) *
          {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal (c i)}.indicator
            (fun t => ENNReal.ofReal (t ^ (p' - 1))) t := by
        intro t
        by_cases ht : t ∈ {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal (c i)}
        · rw [indicator_of_mem ht, indicator_of_mem ht, mul_comm]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero, mul_zero]
      simp_rw [h2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1,
        ENNReal.ofReal_rpow_of_nonneg (hc0 i) hp'0.le, ENNReal.ofReal_mul (sq_nonneg _),
        mul_left_comm, ENNReal.mul_div_cancel (by simpa using hp'0) ENNReal.ofReal_ne_top]
    have hmi : ∀ i, Measurable fun t : ℝ => ENNReal.ofReal (t ^ (p' - 1)) *
        {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal (c i)}.indicator
          (fun _ => ENNReal.ofReal (w i ^ 2)) t := fun i =>
      Measurable.mul (by fun_prop) (measurable_const.indicator
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hc0 i; positivity]
    simp_rw [e1]
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ => hmi i]
    calc _ ≤ ENNReal.ofReal p' * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, {t : ℝ | |k y| ≤ lv t}.indicator
          (fun t => ENNReal.ofReal (4 * t ^ (p' - 3)) * ENNReal.ofReal |k y| ^ (2 : ℝ)) t ∂μ := by
          refine mul_le_mul' le_rfl
            (setLIntegral_mono' (measurableSet_Ioi (a := (0 : ℝ))) fun t ht => ?_)
          have ht : 0 < t := ht
          rw [← Finset.mul_sum]
          have hms : MeasurableSet {y | |k y| ≤ lv t} :=
            measurableSet_le (by fun_prop) measurable_const
          calc _ ≤ ENNReal.ofReal (t ^ (p' - 1)) * (ENNReal.ofReal (4 / t ^ 2) *
                ∫⁻ y in {y | |k y| ≤ lv t}, ‖k y‖ₑ ^ (2 : ℝ) ∂μ) := by
                gcongr
                exact coefficient_distribution hf hw hfw hk hp hp2 hj ht hkj rfl s
            _ = ∫⁻ y in {y | |k y| ≤ lv t},
                ENNReal.ofReal (4 * t ^ (p' - 3)) * ENNReal.ofReal |k y| ^ (2 : ℝ) ∂μ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity)]
                simp_rw [Real.eNorm_eq_ofReal_abs]
                congr 2
                rw [show p' - 3 = (p' - 1) - 2 by ring, Real.rpow_sub ht (p' - 1),
                  Real.rpow_two]
                ring
            _ = _ := by rw [← lintegral_indicator hms]; rfl
      _ = ENNReal.ofReal p' * ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | |k y| ≤ lv t}.indicator
          (fun t => ENNReal.ofReal (4 * t ^ (p' - 3)) * ENNReal.ofReal |k y| ^ (2 : ℝ)) t) ∂μ := by
          rw [lintegral_lintegral_swap hjm.aemeasurable]
      _ ≤ ENNReal.ofReal p' * ∫⁻ y, ENNReal.ofReal (2 ^ p' / (p' - 2) * j ^ (p' - 2)) *
          ‖k y‖ₑ ^ p ∂μ := by
          gcongr with y
          rw [Real.eNorm_eq_ofReal_abs]
          exact inner _ (abs_nonneg _)
      _ ≤ ENNReal.ofReal p' * (ENNReal.ofReal (2 ^ p' / (p' - 2) * j ^ (p' - 2)) *
          ENNReal.ofReal j) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp'0.le]
          congr 1
          rw [show p' - 1 = (p' - 2) + 1 by ring, Real.rpow_add hj, Real.rpow_one]
          ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 main

/-- The constant of the square function estimate for coloured series. -/
noncomputable def colourConst (ζ : ℝ) : ℝ :=
  (2 ^ (2 * ζ / (ζ - 2)) * (ζ / 2)) ^ ((ζ - 2) / ζ)

lemma colourConst_nonneg {ζ : ℝ} (hζ : 2 < ζ) : 0 ≤ colourConst ζ := by
  unfold colourConst; positivity

/-- The square function of a coloured family is controlled by the `L^p` norm of `k`, where
`1/p = 1/2 + 1/ζ`, and the norm of the colouring in `ℓ^ζ` with weights `w_i²`. -/
theorem coloured_squareFunction [SFinite μ] {f : ι → Lp ℝ 2 μ} (hf : Orthonormal ℝ f) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hfw : ∀ i, ∀ᵐ y ∂μ, |f i y| ≤ w i) {k : G → ℝ} (hk : Measurable k)
    {p ζ M : ℝ} {m : ι → ℝ} (hζ : 2 < ζ) (hp : p = 2 * ζ / (ζ + 2)) (hM : 0 < M) (s : Finset ι)
    (hm : ∑ i ∈ s, |m i| ^ ζ * w i ^ 2 ≤ M ^ ζ) :
    ENNReal.ofReal (∑ i ∈ s, (m i * ∫ y, k y * f i y ∂μ) ^ 2) ≤
      ENNReal.ofReal (colourConst ζ * M ^ 2) * (∫⁻ y, ‖k y‖ₑ ^ p ∂μ) ^ (2 / p) := by
  have hζ0 : 0 < ζ := by linarith
  have hζ2 : 0 < ζ - 2 := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ (by positivity)]; linarith
  have hp2 : p < 2 := by rw [hp, div_lt_iff₀ (by positivity)]; linarith
  have hC : 0 < colourConst ζ := by unfold colourConst; positivity
  set J := ∫⁻ y, ‖k y‖ₑ ^ p ∂μ with hJ
  rcases eq_or_ne J 0 with h0 | h0
  · have hk0 : (fun y => ‖k y‖ₑ) =ᵐ[μ] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp0.le (by fun_prop) h0
    have : ∀ i, ∫ y, k y * f i y ∂μ = 0 := by
      intro i
      rw [integral_congr_ae (g := fun _ => 0), integral_zero]
      filter_upwards [hk0] with y hy
      have : k y = 0 := by simpa using hy
      simp [this]
    simp [this]
  rcases eq_or_ne J ⊤ with ht | ht
  · rw [ht, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top]
    · exact le_top
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  set j := J.toReal with hj
  have hj0 : 0 < j := ENNReal.toReal_pos h0 ht
  have hJj : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal ht).symm
  set p' := p / (p - 1) with hp'
  have hp'v : p' = 2 * ζ / (ζ - 2) := by
    have h1 : p - 1 = (ζ - 2) / (ζ + 2) := by rw [hp]; field_simp; ring
    rw [hp', h1, hp]; field_simp
  have hp'0 : 0 < p' := by rw [hp'v]; positivity
  have hHY := weighted_hausdorff_young hf hw hfw hk hp1 hp2 hp' hj0 (by rw [← hJj]) s
  set c : ι → ℝ := fun i => |∫ y, k y * f i y ∂μ| / w i with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => div_nonneg (abs_nonneg _) (hw i).le
  have hconj : (ζ / 2).HolderConjugate (p' / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    rw [hp'v]; field_simp; ring
  have hol := Real.inner_le_Lp_mul_Lq_of_nonneg s hconj
    (f := fun i => |m i| ^ (2 : ℝ) * w i ^ (4 / ζ)) (g := fun i => c i ^ (2 : ℝ) * w i ^ (4 / p'))
    (fun i _ => by have := (hw i).le; positivity)
    (fun i _ => by have := (hw i).le; have := hc0 i; positivity)
  have t1 : ∀ i, |m i| ^ (2 : ℝ) * w i ^ (4 / ζ) * (c i ^ (2 : ℝ) * w i ^ (4 / p')) =
      (m i * ∫ y, k y * f i y ∂μ) ^ 2 := by
    intro i
    have hwi := hw i
    have e : w i ^ (4 / ζ) * w i ^ (4 / p') = w i ^ 2 := by
      rw [← Real.rpow_add hwi, ← Real.rpow_two]; congr 1; rw [hp'v]; field_simp; ring
    calc _ = |m i| ^ (2 : ℝ) * c i ^ (2 : ℝ) * (w i ^ (4 / ζ) * w i ^ (4 / p')) := by ring
      _ = _ := by
        rw [e, Real.rpow_two, Real.rpow_two, hc]
        simp only
        rw [div_pow, sq_abs, sq_abs]
        field_simp
  have t2 : ∀ i, (|m i| ^ (2 : ℝ) * w i ^ (4 / ζ)) ^ (ζ / 2) = |m i| ^ ζ * w i ^ 2 := by
    intro i
    have hwi := hw i
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul hwi.le, ← Real.rpow_two (w i), show 2 * (ζ / 2) = ζ by ring,
      show 4 / ζ * (ζ / 2) = 2 by field_simp; norm_num]
  have t3 : ∀ i, (c i ^ (2 : ℝ) * w i ^ (4 / p')) ^ (p' / 2) = w i ^ 2 * c i ^ p' := by
    intro i
    have hwi := hw i
    have hci := hc0 i
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hci,
      ← Real.rpow_mul hwi.le, ← Real.rpow_two (w i), mul_comm, show 2 * (p' / 2) = p' by ring,
      show 4 / p' * (p' / 2) = 2 by field_simp; norm_num]
  simp_rw [t1, t2, t3] at hol
  have hmn : 0 ≤ ∑ i ∈ s, |m i| ^ ζ * w i ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have hcn : 0 ≤ ∑ i ∈ s, w i ^ 2 * c i ^ p' :=
    Finset.sum_nonneg fun i _ => by have := hc0 i; positivity
  rw [hJj, ENNReal.ofReal_rpow_of_nonneg hj0.le (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine hol.trans ?_
  have hp'2 : 0 < p' - 2 := by
    have : p' - 2 = 4 / (ζ - 2) := by rw [hp'v]; field_simp; ring
    rw [this]; positivity
  calc _ ≤ (M ^ ζ) ^ (1 / (ζ / 2)) *
        (2 ^ p' * (p' / (p' - 2)) * j ^ (p' - 1)) ^ (1 / (p' / 2)) := by gcongr
    _ = _ := by
        have e1 : (M ^ ζ) ^ (1 / (ζ / 2)) = M ^ 2 := by
          rw [← Real.rpow_mul hM.le, ← Real.rpow_two]; congr 1; field_simp
        have e2 : p' / (p' - 2) = ζ / 2 := by rw [hp'v]; field_simp; ring
        have e3 : 1 / (p' / 2) = (ζ - 2) / ζ := by rw [hp'v]; field_simp
        have e4 : (p' - 1) * ((ζ - 2) / ζ) = 2 / p := by
          rw [hp'v, hp]; field_simp; ring
        rw [e1, e2, e3, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hj0.le, e4,
          colourConst, ← hp'v]
        ring

end HausdorffYoung

section Series

variable {G ι : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G}

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma pconv_rpow_eq (K g : G → ℝ) {p : ℝ} (hp : 0 ≤ p) (x : G) :
    pconv μ (fun y => ‖K y‖ₑ ^ p) (fun y => ‖g y‖ₑ ^ p) x = ∫⁻ y, ‖K (x - y) * g y‖ₑ ^ p ∂μ := by
  unfold pconv
  refine lintegral_congr fun y => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp]

variable [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {γ : ι → Ω → ℝ}

/-- **Coloured Gaussian series, `2 < ζ < ∞`.**  Let `(f_i)` be orthonormal with `|f_i| ≤ w_i`, let
`∑ |m_i|^ζ w_i² ≤ M^ζ`, and let `1/p = 1/2 + 1/ζ`.  If `p < r`, `p < η`, `0 < q` and
`1/q + 1/2 + 1/ζ = 1/r + 1/η`, then `∑ γ_i m_i K ⋆ (g f_i)` converges in `L^q`, with an explicit
bound. -/
theorem coloured_gamma_young [Countable ι] (hγ : IsGaussianFamily Pr γ) {f : ι → Lp ℝ 2 μ}
    (hf : Orthonormal ℝ f) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hfw : ∀ i, ∀ᵐ y ∂μ, |f i y| ≤ w i)
    {m : ι → ℝ} {K g : G → ℝ} (hK : Measurable K) (hg : Measurable g) {p r η q ζ A M : ℝ}
    (hζ : 2 < ζ) (hp : p = 2 * ζ / (ζ + 2)) (hr : p < r) (hη : p < η) (hq : 0 < q) (hA : 0 < A)
    (hM : 0 < M) (hrel : 1 / q + 1 / 2 + 1 / ζ = 1 / r + 1 / η)
    (hm : ∀ s : Finset ι, ∑ i ∈ s, |m i| ^ ζ * w i ^ 2 ≤ M ^ ζ)
    (hKw : WeakBound μ r A fun x => ‖K x‖ₑ) (hgη : ∫⁻ y, ‖g y‖ₑ ^ η ∂μ ≠ ⊤) :
    SeriesBound Pr μ γ (fun i x => m i * youngOp μ K g (f i) x) q (gaussMoment q *
      (ENNReal.ofReal ((colourConst ζ * M ^ 2) ^ (q / 2) *
        (youngConst (r / p) (η / p) (q / p) * A ^ p) ^ (q / p)) *
        (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η))) := by
  have hp0 : 0 < p := by rw [hp]; positivity
  have hC := colourConst_nonneg hζ
  refine seriesBound_of_pconv (μ := μ) hγ
    (fun i => (measurable_youngOp hK hg (f i)).const_mul (m i)) hK hg hp0 hr hη hq hA
    (by positivity) ?_ hKw hgη fun x s => ?_
  · rw [← hrel, hp, one_div_div]; field_simp; ring
  · rw [pconv_rpow_eq K g hp0.le]
    exact coloured_squareFunction hf hw hfw (k := fun y => K (x - y) * g y) (by fun_prop) hζ hp hM s
      (hm s)

/-- **Coloured Gaussian series, `ζ = 2`.**  Here orthogonality is not used. -/
theorem trace_class_gamma_young [Countable ι] (hγ : IsGaussianFamily Pr γ) {f : ι → Lp ℝ 2 μ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hfw : ∀ i, ∀ᵐ y ∂μ, |f i y| ≤ w i)
    {m : ι → ℝ} {K g : G → ℝ} (hK : Measurable K) (hg : Measurable g) {r η q A M : ℝ}
    (hr : 1 < r) (hη : 1 < η) (hq : 0 < q) (hA : 0 < A)
    (hrel : 1 / q + 1 = 1 / r + 1 / η)
    (hm : ∀ s : Finset ι, ∑ i ∈ s, |m i| ^ 2 * w i ^ 2 ≤ M ^ 2)
    (hKw : WeakBound μ r A fun x => ‖K x‖ₑ) (hgη : ∫⁻ y, ‖g y‖ₑ ^ η ∂μ ≠ ⊤) :
    SeriesBound Pr μ γ (fun i x => m i * youngOp μ K g (f i) x) q (gaussMoment q *
      (ENNReal.ofReal ((M ^ 2) ^ (q / 2) * (youngConst r η q * A) ^ q) *
        (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η))) := by
  have key := seriesBound_of_pconv (μ := μ) hγ
    (fun i => (measurable_youngOp hK hg (f i)).const_mul (m i)) hK hg one_pos hr hη hq hA
    (sq_nonneg M) (by rw [← hrel]; norm_num) hKw hgη fun x s => ?_
  · simpa using key
  rw [pconv_rpow_eq K g zero_le_one]
  simp only [ENNReal.rpow_one, div_one]
  set J := ∫⁻ y, ‖K (x - y) * g y‖ₑ ∂μ with hJ
  have h1 : ∀ i, ENNReal.ofReal ((m i * youngOp μ K g (f i) x) ^ 2) ≤
      ENNReal.ofReal (|m i| ^ 2 * w i ^ 2) * J ^ (2 : ℝ) := by
    intro i
    have h2 : ‖youngOp μ K g (f i) x‖ₑ ≤ ENNReal.ofReal (w i) * J := by
      unfold youngOp
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hfw i] with y hy
      rw [eNorm_mul, mul_comm]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hy
    have h3 : ENNReal.ofReal ((m i * youngOp μ K g (f i) x) ^ 2) =
        ENNReal.ofReal (|m i| ^ 2) * ‖youngOp μ K g (f i) x‖ₑ ^ 2 := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), sq_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs (youngOp μ K g (f i) x)]
    rw [h3, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, ENNReal.rpow_two,
      ENNReal.ofReal_pow (hw i).le, ← mul_pow]
    gcongr
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  calc _ ≤ ∑ i ∈ s, ENNReal.ofReal (|m i| ^ 2 * w i ^ 2) * J ^ (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ENNReal.ofReal (∑ i ∈ s, |m i| ^ 2 * w i ^ 2) * J ^ (2 : ℝ) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    _ ≤ _ := by
        gcongr
        exact hm s

end Series

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The sharp range for the kernel `‖x‖^{σ-d}`.**  Let `0 < σ < d`, `2 < ζ`, `0 < η < q`,
`σ/d + 1/q = 1/η + 1/2 - 1/ζ` and `1/η - 1/ζ < 1/2`.  Then the coloured Gaussian series
`∑ γ_i m_i ‖·‖^{σ-d} ⋆ (g f_i)` converges in `L^q`, with a constant which does not depend on the
Gaussian variables, on the system, on the colouring or on `g`. -/
theorem coloured_riesz {σ η q ζ : ℝ} (hζ : 2 < ζ) (hσ : 0 < σ) (hσd : σ < finrank ℝ E)
    (hη : 0 < η) (hηq : η < q) (hrel : σ / finrank ℝ E + 1 / q = 1 / η + 1 / 2 - 1 / ζ)
    (hcond : 1 / η - 1 / ζ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
      {Pr : Measure Ω} [IsProbabilityMeasure Pr] {γ : ι → Ω → ℝ} (_ : IsGaussianFamily Pr γ)
      {f : ι → Lp ℝ 2 μ} (_ : Orthonormal ℝ f) {w : ι → ℝ} (_ : ∀ i, 0 < w i)
      (_ : ∀ i, ∀ᵐ y ∂μ, |f i y| ≤ w i) {m : ι → ℝ} {g : E → ℝ} (_ : Measurable g)
      {M : ℝ} (_ : 0 < M) (_ : ∀ s : Finset ι, ∑ i ∈ s, |m i| ^ ζ * w i ^ 2 ≤ M ^ ζ)
      (_ : ∫⁻ y, ‖g y‖ₑ ^ η ∂μ ≠ ⊤),
      SeriesBound Pr μ γ
        (fun i x => m i * youngOp μ (fun x => ‖x‖ ^ (σ - finrank ℝ E)) g (f i) x) q
        (ENNReal.ofReal (C * M ^ q) * (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η)) := by
  have hd' : (0 : ℝ) < finrank ℝ E := hσ.trans hσd
  have hd : 0 < finrank ℝ E := by exact_mod_cast hd'
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ) with hddef
  have hζ0 : 0 < ζ := by linarith
  have hq : 0 < q := hη.trans hηq
  have hds : 0 < d - σ := by linarith
  set r := d / (d - σ) with hr
  have hr0 : 0 < r := by positivity
  set p := 2 * ζ / (ζ + 2) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : 1 / p = 1 / 2 + 1 / ζ := by rw [hp]; field_simp
  have hr1 : 1 / r = 1 - σ / d := by rw [hr]; field_simp
  have hrel' : 1 / q + 1 / 2 + 1 / ζ = 1 / r + 1 / η := by rw [hr1]; linarith
  have hqη : 1 / q < 1 / η := one_div_lt_one_div_of_lt hη hηq
  have hpr : p < r := (one_div_lt_one_div hr0 hp0).1 (by rw [hp1]; linarith)
  have hpη : p < η := (one_div_lt_one_div hη hp0).1 (by rw [hp1]; linarith)
  have hker : (fun x : E => ‖x‖ ^ (σ - d)) = powerKernel E r := by
    ext x
    rw [powerKernel, ← hddef, hr]
    congr 1; field_simp; ring
  have hu := unitVol_pos μ
  have hKw : WeakBound μ r (unitVol μ ^ (1 / r)) fun x => ‖powerKernel E r x‖ₑ := by
    have := weakBound_powerKernel μ hd hr0
    simpa only [Real.eNorm_of_nonneg (powerKernel_nonneg r _)] using this
  have hC0 := colourConst_nonneg hζ
  have hyc : 0 < youngConst (r / p) (η / p) (q / p) :=
    youngConst_pos (by rwa [lt_div_iff₀ hp0, one_mul]) (by rwa [lt_div_iff₀ hp0, one_mul])
      (by positivity)
  set B := (youngConst (r / p) (η / p) (q / p) * (unitVol μ ^ (1 / r)) ^ p) ^ (q / p) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(gaussMoment q).toReal * (colourConst ζ ^ (q / 2) * B),
    mul_nonneg ENNReal.toReal_nonneg (by positivity), ?_⟩
  intro ι _ Ω _ Pr _ γ hγ f hf w hw hfw m g hg M hM hm hgη
  have key := coloured_gamma_young (μ := μ) hγ hf hw hfw (measurable_powerKernel r) hg hζ hp hpr hpη
    hq (by positivity) hM hrel' hm hKw hgη
  rw [hker]
  convert key using 1
  rw [mul_assoc (gaussMoment q).toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (gaussMoment_ne_top hq), mul_assoc (gaussMoment q)]
  congr 3
  rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_two, ← Real.rpow_mul hM.le,
    show (2 : ℝ) * (q / 2) = q by ring]
  ring

/-- **Necessity of the exponent relations.**  Suppose that the operator `h ↦ ‖·‖^{-d/r} ⋆ (g h)`
satisfies `‖K ⋆ (g f)‖_{L^q} ≤ C w^θ ‖g‖_{L^η}` for all normalised `f ∈ L²` with `|f| ≤ w`; this is
the estimate for a series with one term.  Then `1/q + 1/2 + θ/2 = 1/r + 1/η`.

For `θ = 2/ζ` this is the relation with the term `-1/ζ`.  For `θ = 0`, that is without weights, the
relation does not contain `ζ`. -/
theorem coloured_exponents_necessary (hd : 0 < finrank ℝ E) {r η q θ C : ℝ} (hr : 1 < r)
    (hη : 0 < η) (hq : 0 < q) (hC : 0 ≤ C)
    (h : ∀ (f : Lp ℝ 2 μ) (w : ℝ) (g : E → ℝ), ‖f‖ = 1 → 0 < w → (∀ᵐ y ∂μ, |f y| ≤ w) →
      Measurable g → ∫⁻ x, ‖youngOp μ (powerKernel E r) g f x‖ₑ ^ q ∂μ ≤
        ENNReal.ofReal ((C * w ^ θ) ^ q) * (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η)) :
    1 / q + 1 / 2 + θ / 2 = 1 / r + 1 / η := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ) with hddef
  have hr0 : 0 < r := by linarith
  have hu := unitVol_pos μ
  set c := unitVol μ with hc
  have main : ∀ u : ℝ, 0 < u →
      (2 ^ (-(d / r)) * c ^ (1 / 2 : ℝ)) ^ q * c * u ^ ((-(1 / r) + 1 / 2) * q + 1) ≤
      C ^ q * c ^ (-(1 / 2) * θ * q + q / η) * u ^ (-(1 / 2) * θ * q + q / η) := by
    intro u hu0
    set R := u ^ (1 / d) with hR
    have hR0 : 0 < R := by positivity
    have hRd : R ^ d = u := by
      rw [hR, ← Real.rpow_mul hu0.le, one_div_mul_cancel hd'.ne', Real.rpow_one]
    have hball : μ (ball (0 : E) R) = ENNReal.ofReal (c * u) := by
      rw [measure_ball_eq μ hR0, ← hddef, hRd]
    have hcu : 0 < c * u := by positivity
    set a : ℝ := (c * u) ^ (-(1 / 2) : ℝ) with ha
    have ha0 : 0 < a := by positivity
    have hfin : μ (ball (0 : E) R) ≠ ⊤ := measure_ball_lt_top.ne
    set f : Lp ℝ 2 μ := indicatorConstLp 2 measurableSet_ball hfin a with hf
    have hfae : ⇑f =ᵐ[μ] (ball (0 : E) R).indicator fun _ => a := indicatorConstLp_coeFn
    have hfn : ‖f‖ = 1 := by
      rw [hf, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, hball,
        ENNReal.toReal_ofReal hcu.le, Real.norm_of_nonneg ha0.le, ha, ← Real.rpow_add hcu]
      norm_num
    set g : E → ℝ := (ball (0 : E) R).indicator fun _ => 1 with hg
    have hgm : Measurable g := measurable_const.indicator measurableSet_ball
    have hfw : ∀ᵐ y ∂μ, |f y| ≤ a := by
      filter_upwards [hfae] with y hy
      rw [hy]
      by_cases hyb : y ∈ ball (0 : E) R
      · rw [indicator_of_mem hyb, abs_of_pos ha0]
      · rw [indicator_of_notMem hyb, abs_zero]; exact ha0.le
    have h3 := h f a g hfn ha0 hfw hgm
    have hgint : ∫⁻ y, ‖g y‖ₑ ^ η ∂μ = ENNReal.ofReal (c * u) := by
      rw [← hball, ← lintegral_indicator_one measurableSet_ball]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ ball (0 : E) R <;> simp [hg, hy, hη]
    -- the lower bound on the ball
    have hKint : IntegrableOn (powerKernel E r) (ball 0 (2 * R)) μ := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := d / r) hd ?_ ?_
        (measurable_powerKernel r).aestronglyMeasurable
      · rw [← hddef]; exact div_lt_self hd' hr
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (powerKernel_nonneg r x), one_mul, powerKernel]
    have hlow : ∀ x ∈ ball (0 : E) R,
        (2 * R) ^ (-(d / r)) * (a * (c * u)) ≤ youngOp μ (powerKernel E r) g f x := by
      intro x hx
      have e1 : youngOp μ (powerKernel E r) g f x =
          ∫ y in ball (0 : E) R, powerKernel E r (x - y) * a ∂μ := by
        rw [← integral_indicator measurableSet_ball]
        unfold youngOp
        refine integral_congr_ae ?_
        filter_upwards [hfae] with y hy
        rw [hy]
        by_cases hyb : y ∈ ball (0 : E) R <;> simp [hg, hyb]
      have hsub : ∀ y ∈ ball (0 : E) R, x - y ∈ ball (0 : E) (2 * R) := by
        intro y hy
        rw [mem_ball_zero_iff] at *
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ < 2 * R := by linarith
      have i1 : IntegrableOn (fun y => powerKernel E r (x - y) * a) (ball 0 R) μ := by
        have h1 := (integrable_indicator_iff measurableSet_ball).2 hKint
        have h2 := (h1.comp_sub_left x).integrableOn (s := ball (0 : E) R)
        refine Integrable.mul_const ?_ a
        refine h2.congr_fun (fun y hy => ?_) measurableSet_ball
        simp only
        rw [indicator_of_mem (hsub y hy)]
      have e2 : ∫ y in ball (0 : E) R, (2 * R) ^ (-(d / r)) * a ∂μ =
          (2 * R) ^ (-(d / r)) * (a * (c * u)) := by
        rw [setIntegral_const, measureReal_def, hball, ENNReal.toReal_ofReal hcu.le, smul_eq_mul]
        ring
      rw [e1, ← e2]
      refine integral_mono_ae (integrableOn_const hfin) i1 ?_
      have hne : ∀ᵐ y ∂μ.restrict (ball (0 : E) R), y ≠ x :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [hne, ae_restrict_mem measurableSet_ball] with y hy hyb
      have h1 := hsub y hyb
      rw [mem_ball_zero_iff] at h1
      have h2 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
      simp only [powerKernel, ← hddef]
      gcongr ?_ * _
      exact Real.rpow_le_rpow_of_nonpos h2 h1.le (by simpa using by positivity)
    have h4 : ENNReal.ofReal (((2 * R) ^ (-(d / r)) * (a * (c * u))) ^ q) *
        ENNReal.ofReal (c * u) ≤ ∫⁻ x, ‖youngOp μ (powerKernel E r) g f x‖ₑ ^ q ∂μ := by
      rw [← hball, ← setLIntegral_const]
      refine (setLIntegral_mono' measurableSet_ball fun x hx => ?_).trans
        (setLIntegral_le_lintegral _ _)
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
      gcongr
      have h0 := hlow x hx
      rw [Real.eNorm_of_nonneg (le_trans (by positivity) h0)]
      exact ENNReal.ofReal_le_ofReal h0
    have h5 := h4.trans h3
    rw [hgint, ENNReal.ofReal_rpow_of_nonneg hcu.le (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    have r1 : (2 * R) ^ (-(d / r)) = 2 ^ (-(d / r)) * u ^ (-(1 / r)) := by
      rw [Real.mul_rpow (by norm_num) hR0.le, hR, ← Real.rpow_mul hu0.le]
      congr 2; field_simp
    have r2 : a * (c * u) = c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
      rw [ha, ← Real.mul_rpow hu.le hu0.le]
      nth_rewrite 2 [← Real.rpow_one (c * u)]
      rw [← Real.rpow_add hcu]
      norm_num
    rw [r1, r2] at h5
    calc _ = (2 ^ (-(d / r)) * u ^ (-(1 / r)) * (c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ))) ^ q *
          (c * u) := by
          rw [show 2 ^ (-(d / r)) * u ^ (-(1 / r)) * (c ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) =
            2 ^ (-(d / r)) * c ^ (1 / 2 : ℝ) * u ^ (-(1 / r) + 1 / 2) by
              rw [Real.rpow_add hu0]; ring,
            Real.mul_rpow (x := 2 ^ (-(d / r)) * c ^ (1 / 2 : ℝ)) (by positivity) (by positivity),
            ← Real.rpow_mul hu0.le, Real.rpow_add hu0, Real.rpow_one]
          ring
      _ ≤ _ := h5
      _ = _ := by
          rw [ha, ← Real.rpow_mul hcu.le, Real.mul_rpow hC (by positivity), ← Real.rpow_mul hcu.le,
            mul_assoc, ← Real.rpow_add hcu, Real.mul_rpow hu.le hu0.le, ← mul_assoc (C ^ q)]
  have h6 := exponents_eq_of_forall_le (by positivity) main
  have h7 : q * (1 / q + 1 / 2 + θ / 2) = q * (1 / r + 1 / η) := by
    field_simp at h6 ⊢
    linarith
  exact mul_left_cancel₀ hq.ne' h7

/-- If the weights are omitted, the estimate fails at the sharp relation for every finite `ζ`. -/
theorem unweighted_colouring_fails (hd : 0 < finrank ℝ E) {r η q ζ : ℝ} (hr : 1 < r) (hη : 0 < η)
    (hq : 0 < q) (hζ : 0 < ζ) (hrel : 1 / q + 1 / 2 + 1 / ζ = 1 / r + 1 / η) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 μ) (g : E → ℝ), ‖f‖ = 1 → Measurable g →
      ∫⁻ x, ‖youngOp μ (powerKernel E r) g f x‖ₑ ^ q ∂μ ≤
        ENNReal.ofReal (C ^ q) * (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η) := by
  rintro ⟨C, hC, h⟩
  have := coloured_exponents_necessary μ hd (θ := 0) hr hη hq hC
    (fun f w g hf _ _ hg => by simpa using h f g hf hg)
  have h2 : 0 < 1 / ζ := by positivity
  linarith

end FiniteDimensional

end WeakGammaColouredRiesz
