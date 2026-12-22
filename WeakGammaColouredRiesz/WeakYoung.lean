import Mathlib

/-!
# Convolution with kernels in weak Lebesgue spaces

For a measurable commutative group with an invariant measure we prove
`‖F ⋆ V‖_P ≤ C ‖F‖_{p₁,∞} ‖V‖_{p₂}` for `1 < p₁`, `1 < p₂`, `P < ∞` and `1/P + 1 = 1/p₁ + 1/p₂`,
with an explicit constant, by cutting both functions at levels which depend on the height of the
convolution.
-/

open MeasureTheory Set
open scoped ENNReal

namespace WeakGammaColouredRiesz

section Layer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The weak Lebesgue quasi-norm of order `p` of `F` is at most `A`. -/
def WeakBound (μ : Measure α) (p A : ℝ) (F : α → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤ ENNReal.ofReal ((A / t) ^ p)

lemma lintegral_Ioc_rpow {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ (c - 1)) = ENNReal.ofReal (a ^ c / c) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl (by linarith))]
  · rw [sub_add_cancel, Real.zero_rpow hc.ne', sub_zero]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

lemma lintegral_Ioi_rpow {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (t ^ (-p)) = ENNReal.ofReal (s ^ (1 - p) / (p - 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_Ioi_rpow_of_lt (by linarith) hs]
  · congr 1
    rw [show -p + 1 = -(p - 1) by ring, show 1 - p = -(p - 1) by ring, div_neg, neg_div, neg_neg]
  · exact integrableOn_Ioi_rpow_of_lt (by linarith) hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hs.trans ht).le _

/-- The part of `(0, ∞)` below the level `a`. -/
lemma setLIntegral_below (a : ℝ≥0∞) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < a}.indicator φ t =
      ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < a}, φ t := by
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hm, Measure.restrict_restrict hm]
  congr 2
  ext t; simp [and_comm]

lemma below_ofReal (r : ℝ) :
    {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal r} = Ioo 0 r := by
  ext t
  simp only [mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).1 h⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).2 h⟩

lemma lintegral_below_rpow {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < a}, ENNReal.ofReal (t ^ (c - 1)) =
      a ^ c / ENNReal.ofReal c := by
  have fin : ∀ r : ℝ, 0 ≤ r →
      ∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal r},
        ENNReal.ofReal (t ^ (c - 1)) = ENNReal.ofReal r ^ c / ENNReal.ofReal c := by
    intro r hr
    rw [below_ofReal, setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_Ioc_rpow hc hr,
      ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_rpow_of_nonneg hr hc.le]
  induction a with
  | coe r => simpa using fin r r.2
  | top =>
    rw [ENNReal.top_rpow_of_pos hc, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have h1 : (r : ℝ≥0∞) = ENNReal.ofReal ((c * r) ^ (1 / c)) ^ c / ENNReal.ofReal c := by
      have h0 : 0 ≤ c * (r : ℝ) := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hc.le, ← Real.rpow_mul h0,
        one_div_mul_cancel hc.ne', Real.rpow_one, ← ENNReal.ofReal_div_of_pos hc,
        mul_div_cancel_left₀ _ hc.ne']
      simp
    rw [h1, ← fin _ (by positivity)]
    refine lintegral_mono_set fun t ht => ⟨ht.1, ENNReal.ofReal_lt_top⟩

/-- The layer cake formula for functions with values in `[0, ∞]`. -/
theorem lintegral_rpow_eq_meas_lt [SFinite μ] {Φ : α → ℝ≥0∞} (hΦ : Measurable Φ) {c : ℝ}
    (hc : 0 < c) :
    ∫⁻ x, Φ x ^ c ∂μ = ENNReal.ofReal c *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (c - 1)) * μ {x | ENNReal.ofReal t < Φ x} := by
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have hpt : ∀ x, Φ x ^ c = ENNReal.ofReal c * ∫⁻ t in Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < Φ x}.indicator (fun t => ENNReal.ofReal (t ^ (c - 1))) t := by
    intro x
    rw [setLIntegral_below, lintegral_below_rpow hc,
      ENNReal.mul_div_cancel hc0 ENNReal.ofReal_ne_top]
  have hS : MeasurableSet {z : α × ℝ | ENNReal.ofReal z.2 < Φ z.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hm : Measurable (fun z : α × ℝ =>
      {z : α × ℝ | ENNReal.ofReal z.2 < Φ z.1}.indicator
        (fun z => ENNReal.ofReal (z.2 ^ (c - 1))) z) :=
    Measurable.indicator (by fun_prop) hS
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    have hSt : MeasurableSet {x | ENNReal.ofReal t < Φ x} := measurableSet_lt measurable_const hΦ
    rw [← lintegral_indicator_const hSt]
    rfl
  · exact hm.aemeasurable

/-- The integral of a function in weak `L^p`, `p > 1`, over the set where it is large. -/
lemma lintegral_high_le [SFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) {p s : ℝ} (hp : 1 < p)
    (hs : 0 < s) (h : WeakBound μ p 1 F) :
    ∫⁻ x in {x | ENNReal.ofReal s < F x}, F x ∂μ ≤ ENNReal.ofReal (p / (p - 1) * s ^ (1 - p)) := by
  have h1 := lintegral_rpow_eq_meas_lt (μ := μ.restrict {x | ENNReal.ofReal s < F x}) hF one_pos
  simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero] at h1
  rw [h1]
  have hms : MeasurableSet {x | ENNReal.ofReal s < F x} := measurableSet_lt measurable_const hF
  have hb : ∀ t : ℝ, 0 < t → (μ.restrict {x | ENNReal.ofReal s < F x}) {x | ENNReal.ofReal t < F x}
      ≤ ENNReal.ofReal ((max t s) ^ (-p)) := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hF)]
    refine le_trans (measure_mono ?_) ((h (max t s) (by positivity)).trans (le_of_eq ?_))
    · rintro x ⟨hx1, hx2⟩
      rcases max_choice t s with h | h <;> simp only [mem_ofPred_eq, h] <;> assumption
    · rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs.le).symm
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans ?_
  have e1 : ∫⁻ t in Ioc 0 s, (μ.restrict {x | ENNReal.ofReal s < F x}) {x | ENNReal.ofReal t < F x}
      ≤ ENNReal.ofReal (s ^ (1 - p)) := by
    calc _ ≤ ∫⁻ t in Ioc 0 s, ENNReal.ofReal (s ^ (-p)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => (hb t ht.1).trans ?_
          rw [max_eq_right ht.2]
      _ = ENNReal.ofReal (s ^ (1 - p)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 1 - p = -p + 1 by ring, Real.rpow_add hs, Real.rpow_one]
  have e2 : ∫⁻ t in Ioi s, (μ.restrict {x | ENNReal.ofReal s < F x}) {x | ENNReal.ofReal t < F x}
      ≤ ENNReal.ofReal (s ^ (1 - p) / (p - 1)) := by
    rw [← lintegral_Ioi_rpow hp hs]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => (hb t (hs.trans ht)).trans ?_
    rw [max_eq_left (le_of_lt ht)]
  refine (add_le_add e1 e2).trans ?_
  have hp1 : 0 < p - 1 := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; field_simp; ring

/-- The integral of the `q`-th power of a function in weak `L^p`, `p < q`, over the set where it is
small. -/
lemma lintegral_low_le [SFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) {p q s : ℝ} (hp : 0 < p)
    (hpq : p < q) (hs : 0 < s) (h : WeakBound μ p 1 F) :
    ∫⁻ x in {x | F x ≤ ENNReal.ofReal s}, F x ^ q ∂μ ≤
      ENNReal.ofReal (q / (q - p) * s ^ (q - p)) := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := by linarith
  rw [lintegral_rpow_eq_meas_lt hF hq]
  have hb : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ (q - 1)) *
      (μ.restrict {x | F x ≤ ENNReal.ofReal s}) {x | ENNReal.ofReal t < F x} ≤
      (Ioc 0 s).indicator (fun t => ENNReal.ofReal (t ^ (q - p - 1))) t := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hF)]
    by_cases hts : t ≤ s
    · rw [indicator_of_mem (show t ∈ Ioc 0 s from ⟨ht, hts⟩)]
      calc _ ≤ ENNReal.ofReal (t ^ (q - 1)) * ENNReal.ofReal ((1 / t) ^ p) := by
            gcongr
            exact (measure_mono inter_subset_left).trans (h t ht)
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), one_div, Real.inv_rpow ht.le,
              ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
            congr 2; ring
    · have : {x | ENNReal.ofReal t < F x} ∩ {x | F x ≤ ENNReal.ofReal s} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro hx
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (not_le.1 hts).le) hx
      simp [this]
  calc _ ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
        (Ioc 0 s).indicator (fun t => ENNReal.ofReal (t ^ (q - p - 1))) t := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => hb t ht)
    _ = ENNReal.ofReal q * ENNReal.ofReal (s ^ (q - p) / (q - p)) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 Ioc_subset_Ioi_self, lintegral_Ioc_rpow hqp hs.le]
    _ = _ := by
        rw [← ENNReal.ofReal_mul hq.le]; congr 1; ring

end Layer

section Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- The convolution of two functions with values in `[0, ∞]`. -/
noncomputable def pconv (μ : Measure G) (F V : G → ℝ≥0∞) (x : G) : ℝ≥0∞ :=
  ∫⁻ y, F (x - y) * V y ∂μ

variable {μ : Measure G} [SFinite μ]

lemma measurable_pconv {F V : G → ℝ≥0∞} (hF : Measurable F) (hV : Measurable V) :
    Measurable (pconv μ F V) := by
  unfold pconv
  exact Measurable.lintegral_prod_right' (f := fun z : G × G => F (z.1 - z.2) * V z.2)
    (by fun_prop)

variable [μ.IsAddLeftInvariant]

lemma lintegral_pconv {F V : G → ℝ≥0∞} (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ x, pconv μ F V x ∂μ = (∫⁻ x, F x ∂μ) * ∫⁻ x, V x ∂μ := by
  unfold pconv
  rw [lintegral_lintegral_swap (by fun_prop)]
  rw [← lintegral_const_mul _ hV]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_right_eq_self (fun x => F x) y]

variable [μ.IsNegInvariant]

lemma pconv_le_holder {F V : G → ℝ≥0∞} (hF : Measurable F) (hV : Measurable V) {p q : ℝ}
    (hpq : p.HolderConjugate q) (x : G) :
    pconv μ F V x ≤ (∫⁻ y, F y ^ p ∂μ) ^ (1 / p) * (∫⁻ y, V y ^ q ∂μ) ^ (1 / q) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun y => F (x - y)) (g := V) (by fun_prop) hV.aemeasurable
  rwa [lintegral_sub_left_eq_self (fun y => F y ^ p) x] at h

lemma pconv_le_sup {F V : G → ℝ≥0∞} {b : ℝ≥0∞} (hb : ∀ y, V y ≤ b)
    (hF : Measurable F) (x : G) : pconv μ F V x ≤ (∫⁻ y, F y ∂μ) * b := by
  unfold pconv
  calc _ ≤ ∫⁻ y, F (x - y) * b ∂μ := lintegral_mono fun y => by gcongr; exact hb y
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop), lintegral_sub_left_eq_self]

/-- The constant which fixes the level at which the second factor is cut. -/
noncomputable def levelConst (p₁ P : ℝ) : ℝ :=
  (1 - 1 / p₁) / 4 * (4 * (P / p₁)) ^ (-(P * (1 - 1 / p₁)))

/-- The constant in the convolution inequality. -/
noncomputable def youngConst (p₁ p₂ P : ℝ) : ℝ :=
  (p₂ / (p₂ - 1) / 2 * levelConst p₁ P ^ (-p₂)) ^ (1 / P)

lemma levelConst_pos {p₁ P : ℝ} (h₁ : 1 < p₁) (hP : 0 < P) : 0 < levelConst p₁ P := by
  have : 0 < 1 - 1 / p₁ := by rw [sub_pos, div_lt_one (by linarith)]; exact h₁
  unfold levelConst; positivity

lemma youngConst_pos {p₁ p₂ P : ℝ} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P) :
    0 < youngConst p₁ p₂ P := by
  have := levelConst_pos h₁ hP
  have : 0 < p₂ - 1 := by linarith
  unfold youngConst; positivity

/-- The distribution function of the convolution is controlled by the part of `V` above the level
`B t^{P/p₂}`. -/
lemma meas_pconv_le {F V : G → ℝ≥0∞} (hF : Measurable F) (hV : Measurable V) {p₁ p₂ P : ℝ}
    (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P) (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂)
    (hFw : WeakBound μ p₁ 1 F) (hVn : ∫⁻ y, V y ^ p₂ ∂μ ≤ 1) {t b : ℝ} (ht : 0 < t)
    (hbdef : b = levelConst p₁ P * t ^ (P / p₂)) :
    μ {x | ENNReal.ofReal t < pconv μ F V x} ≤
      ENNReal.ofReal (1 / (2 * b)) * ∫⁻ y in {y | ENNReal.ofReal b < V y}, V y ∂μ := by
  have hp₁ : 0 < p₁ := by linarith
  have hp₂ : 0 < p₂ := by linarith
  set κ : ℝ := P / p₁ with hκ
  have hκ0 : 0 < κ := by positivity
  set q : ℝ := p₂ / (p₂ - 1) with hq
  have hpq : q.HolderConjugate p₂ := (Real.HolderConjugate.conjExponent h₂).symm
  have hq0 : 0 < q := hpq.pos
  have hq1 : 1 / q = 1 / p₁ - 1 / P := by
    have := hpq.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at this; linarith
  have hκq : 1 / κ = 1 - p₁ / q := by
    rw [hκ, div_eq_mul_one_div p₁ q, hq1]; field_simp; ring
  have hp₁q : p₁ < q := by
    have : 0 < 1 / κ := by positivity
    rw [hκq, sub_pos, div_lt_one hq0] at this; exact this
  have hκ1 : 1 ≤ κ := by
    have h1 : 1 / κ ≤ 1 := by rw [hκq]; have : 0 < p₁ / q := by positivity
                              linarith
    rwa [div_le_one hκ0] at h1
  set s : ℝ := (t / (4 * κ)) ^ κ with hs
  have hs0 : 0 < s := by positivity
  have hB := levelConst_pos h₁ hP
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have hmFs : MeasurableSet {x | ENNReal.ofReal s < F x} := measurableSet_lt measurable_const hF
  have hmVb : MeasurableSet {x | ENNReal.ofReal b < V x} := measurableSet_lt measurable_const hV
  set Fh := {x | ENNReal.ofReal s < F x}.indicator F with hFh
  set Fl := {x | ENNReal.ofReal s < F x}ᶜ.indicator F with hFl
  set Vh := {x | ENNReal.ofReal b < V x}.indicator V with hVh
  set Vl := {x | ENNReal.ofReal b < V x}ᶜ.indicator V with hVl
  have mFh : Measurable Fh := hF.indicator hmFs
  have mFl : Measurable Fl := hF.indicator hmFs.compl
  have mVh : Measurable Vh := hV.indicator hmVb
  have mVl : Measurable Vl := hV.indicator hmVb.compl
  have hFsum : ∀ x, F x = Fl x + Fh x := fun x =>
    (indicator_compl_add_self_apply _ F x).symm
  have hVsum : ∀ x, V x = Vl x + Vh x := fun x =>
    (indicator_compl_add_self_apply _ V x).symm
  -- the exponents
  have hβ : P / p₂ = 1 + κ * (p₁ - 1) := by
    have : 1 / p₂ = 1 / P + 1 - 1 / p₁ := by linarith
    rw [div_eq_mul_one_div, this, hκ]; field_simp; ring
  have hint : ∫⁻ x, Fh x ∂μ ≤ ENNReal.ofReal (t / (4 * b)) := by
    rw [hFh, lintegral_indicator hmFs]
    refine (lintegral_high_le hF h₁ hs0 hFw).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have e1 : s ^ (1 - p₁) = t ^ (-(κ * (p₁ - 1))) * (4 * κ) ^ (κ * (p₁ - 1)) := by
      rw [hs, ← Real.rpow_mul (by positivity), Real.div_rpow ht.le (by positivity),
        show κ * (1 - p₁) = -(κ * (p₁ - 1)) by ring, Real.rpow_neg (by positivity : 0 ≤ 4 * κ),
        div_inv_eq_mul]
    have e2 : b = (1 - 1 / p₁) / 4 * (4 * κ) ^ (-(κ * (p₁ - 1))) * (t * t ^ (κ * (p₁ - 1))) := by
      rw [hbdef, hβ, Real.rpow_add ht, Real.rpow_one, levelConst]
      congr 4
      rw [hκ]; field_simp
    rw [e1, e2, Real.rpow_neg ht.le, Real.rpow_neg (by positivity : 0 ≤ 4 * κ)]
    have hp : p₁ - 1 ≠ 0 := by linarith
    have a1 : 0 < t ^ (κ * (p₁ - 1)) := by positivity
    have a2 : 0 < (4 * κ) ^ (κ * (p₁ - 1)) := by positivity
    generalize t ^ (κ * (p₁ - 1)) = u at *
    generalize (4 * κ) ^ (κ * (p₁ - 1)) = v at *
    field_simp
  -- three pieces
  have i1 : ∀ x, pconv μ Fl V x ≤ ENNReal.ofReal (t / 4) := by
    intro x
    refine (pconv_le_holder mFl hV hpq x).trans ?_
    have h1 : (∫⁻ y, V y ^ p₂ ∂μ) ^ (1 / p₂) ≤ 1 := by
      calc _ ≤ (1 : ℝ≥0∞) ^ (1 / p₂) := by gcongr
        _ = 1 := ENNReal.one_rpow _
    have h2 : ∫⁻ y, Fl y ^ q ∂μ ≤ ENNReal.ofReal (q / (q - p₁) * s ^ (q - p₁)) := by
      refine le_trans (le_of_eq ?_) (lintegral_low_le hF hp₁ hp₁q hs0 hFw)
      have hset : {x | F x ≤ ENNReal.ofReal s} = {x | ENNReal.ofReal s < F x}ᶜ := by
        ext y; simp
      rw [hset, ← lintegral_indicator hmFs.compl]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ {x | ENNReal.ofReal s < F x}ᶜ
      · simp only [hFl, indicator_of_mem hy]
      · simp only [hFl, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hq0]
    have hqκ : q / (q - p₁) = κ := by
      have : 1 / κ = (q - p₁) / q := by rw [hκq]; field_simp
      rw [← one_div_one_div κ, this, one_div_div]
    calc _ ≤ ENNReal.ofReal (q / (q - p₁) * s ^ (q - p₁)) ^ (1 / q) * 1 := by gcongr
      _ = ENNReal.ofReal (κ ^ (1 / q) * (t / (4 * κ))) := by
          rw [mul_one, hqκ, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow hκ0.le (by positivity), ← Real.rpow_mul hs0.le, hs,
            ← Real.rpow_mul (by positivity)]
          have : κ * ((q - p₁) * (1 / q)) = 1 := by
            have : (q - p₁) * (1 / q) = 1 / κ := by rw [hκq]; field_simp
            rw [this]; field_simp
          rw [this, Real.rpow_one]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have : κ ^ (1 / q) ≤ κ := by
            conv_rhs => rw [← Real.rpow_one κ]
            apply Real.rpow_le_rpow_of_exponent_le hκ1
            rw [div_le_one hq0]; linarith
          calc _ ≤ κ * (t / (4 * κ)) := by gcongr
            _ = t / 4 := by field_simp
  have i2 : ∀ x, pconv μ Fh Vl x ≤ ENNReal.ofReal (t / 4) := by
    intro x
    refine (pconv_le_sup (b := ENNReal.ofReal b) ?_ mFh x).trans ?_
    · intro y
      by_cases hy : ENNReal.ofReal b < V y
      · simp [hVl, hy]
      · simp [hVl, not_lt.1 hy]
    · calc _ ≤ ENNReal.ofReal (t / (4 * b)) * ENNReal.ofReal b := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  have hsplit : ∀ x, pconv μ F V x = pconv μ Fl V x + pconv μ Fh Vl x + pconv μ Fh Vh x := by
    intro x
    unfold pconv
    rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [hFsum (x - y), add_mul, add_assoc, ← mul_add, ← hVsum]
  have hsub : {x | ENNReal.ofReal t < pconv μ F V x} ⊆
      {x | ENNReal.ofReal (t / 2) ≤ pconv μ Fh Vh x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    by_contra hcon
    rw [not_le] at hcon
    refine absurd hx (not_lt.2 ?_)
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal (t / 4) + ENNReal.ofReal (t / 4) + ENNReal.ofReal (t / 2) := by
          gcongr
          · exact i1 x
          · exact i2 x
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine (measure_mono hsub).trans ?_
  have ht2 : ENNReal.ofReal (t / 2) ≠ 0 := by simpa using ht
  refine (meas_ge_le_lintegral_div (measurable_pconv mFh mVh).aemeasurable ht2
    ENNReal.ofReal_ne_top).trans ?_
  rw [lintegral_pconv mFh mVh, hVh, lintegral_indicator hmVb, ENNReal.div_eq_inv_mul, ← mul_assoc]
  gcongr
  calc _ ≤ (ENNReal.ofReal (t / 2))⁻¹ * ENNReal.ofReal (t / (4 * b)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp; ring

lemma lintegral_pconv_rpow_le_one {F V : G → ℝ≥0∞} (hF : Measurable F) (hV : Measurable V)
    {p₁ p₂ P : ℝ} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P)
    (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂)
    (hFw : WeakBound μ p₁ 1 F) (hVn : ∫⁻ y, V y ^ p₂ ∂μ ≤ 1) :
    ∫⁻ x, pconv μ F V x ^ P ∂μ ≤
      ENNReal.ofReal (youngConst p₁ p₂ P ^ P) * ∫⁻ y, V y ^ p₂ ∂μ := by
  have hp₁ : 0 < p₁ := by linarith
  have hp₂ : 0 < p₂ := by linarith
  have hB := levelConst_pos h₁ hP
  set B := levelConst p₁ P with hBdef
  set β := P / p₂ with hβ
  have hβ0 : 0 < β := by positivity
  have hPβ : P - β = P * (1 - 1 / p₂) := by rw [hβ]; ring
  have h2' : 0 < 1 - 1 / p₂ := by rw [sub_pos, div_lt_one hp₂]; exact h₂
  have hPβ0 : 0 < P - β := by rw [hPβ]; positivity
  rw [lintegral_rpow_eq_meas_lt (measurable_pconv hF hV) hP]
  -- insert the bound for the distribution function
  have step : ∀ t : ℝ, 0 < t → ENNReal.ofReal (t ^ (P - 1)) *
      μ {x | ENNReal.ofReal t < pconv μ F V x} ≤
      ∫⁻ y, {y | ENNReal.ofReal (B * t ^ β) < V y}.indicator
        (fun y => ENNReal.ofReal (1 / (2 * B) * t ^ (P - β - 1)) * V y) y ∂μ := by
    intro t ht
    have hm : MeasurableSet {y | ENNReal.ofReal (B * t ^ β) < V y} :=
      measurableSet_lt measurable_const hV
    rw [lintegral_indicator hm, lintegral_const_mul _ hV]
    calc _ ≤ ENNReal.ofReal (t ^ (P - 1)) * (ENNReal.ofReal (1 / (2 * (B * t ^ β))) *
          ∫⁻ y in {y | ENNReal.ofReal (B * t ^ β) < V y}, V y ∂μ) := by
          gcongr
          exact meas_pconv_le hF hV h₁ h₂ hP hrel hFw hVn ht rfl
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [show P - β - 1 = (P - 1) - β by ring, Real.rpow_sub ht (P - 1)]
          field_simp
  have hS : MeasurableSet {z : ℝ × G | ENNReal.ofReal (B * z.1 ^ β) < V z.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hjm : Measurable (fun z : ℝ × G => {y | ENNReal.ofReal (B * z.1 ^ β) < V y}.indicator
        (fun y => ENNReal.ofReal (1 / (2 * B) * z.1 ^ (P - β - 1)) * V y) z.2) :=
    Measurable.indicator (f := fun z : ℝ × G =>
      ENNReal.ofReal (1 / (2 * B) * z.1 ^ (P - β - 1)) * V z.2) (by fun_prop) hS
  -- the inner integral in `t`
  have inner : ∀ v : ℝ≥0∞, ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal (B * t ^ β) < v}.indicator
      (fun t => ENNReal.ofReal (1 / (2 * B) * t ^ (P - β - 1)) * v) t ≤
      ENNReal.ofReal (1 / (2 * B) / (P - β) * B ^ (-(p₂ - 1))) * v ^ p₂ := by
    intro v
    set w : ℝ≥0∞ := (v / ENNReal.ofReal B) ^ (1 / β) with hw
    have hB0 : ENNReal.ofReal B ≠ 0 := by simpa using hB
    have hle : ∀ t ∈ Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal (B * t ^ β) < v}.indicator
        (fun t => ENNReal.ofReal (1 / (2 * B) * t ^ (P - β - 1)) * v) t =
        {t : ℝ | ENNReal.ofReal t < w}.indicator
        (fun t => ENNReal.ofReal (1 / (2 * B)) * v * ENNReal.ofReal (t ^ (P - β - 1))) t := by
      intro t ht
      have ht : 0 < t := ht
      have hiff : ENNReal.ofReal (B * t ^ β) < v ↔ ENNReal.ofReal t < w := by
        rw [hw, ← ENNReal.rpow_lt_rpow_iff (z := β) hβ0 (x := ENNReal.ofReal t),
          ← ENNReal.rpow_mul, one_div_mul_cancel hβ0.ne', ENNReal.rpow_one,
          ENNReal.lt_div_iff_mul_lt (Or.inl hB0) (Or.inl ENNReal.ofReal_ne_top),
          ENNReal.ofReal_rpow_of_nonneg ht.le hβ0.le, ← ENNReal.ofReal_mul (by positivity),
          mul_comm B]
      by_cases h : ENNReal.ofReal t < w
      · rw [indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal (B * t ^ β) < v} from hiff.2 h),
          indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t < w} from h),
          ENNReal.ofReal_mul (by positivity)]
        ring
      · rw [indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal (B * t ^ β) < v} from
            fun h' => h (hiff.1 h')),
          indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t < w} from h)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hle, setLIntegral_below,
      lintegral_const_mul _ (by fun_prop), lintegral_below_rpow hPβ0]
    have hexp : 1 / β * (P - β) = p₂ - 1 := by rw [hβ]; field_simp
    have hp21 : 0 ≤ p₂ - 1 := by linarith
    rw [hw, ← ENNReal.rpow_mul, hexp, ENNReal.div_rpow_of_nonneg _ _ hp21]
    apply le_of_eq
    have hv : v ^ p₂ = v * v ^ (p₂ - 1) := by
      conv_lhs => rw [show p₂ = 1 + (p₂ - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp21, ENNReal.rpow_one]
    rw [hv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hPβ0,
      Real.rpow_neg hB.le, ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hB.le hp21]
    simp only [div_eq_mul_inv]
    ring
  calc _ ≤ ENNReal.ofReal P * ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y, {y | ENNReal.ofReal (B * t ^ β) < V y}.indicator
        (fun y => ENNReal.ofReal (1 / (2 * B) * t ^ (P - β - 1)) * V y) y ∂μ := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => step t ht)
    _ = ENNReal.ofReal P * ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal (B * t ^ β) < V y}.indicator
        (fun t => ENNReal.ofReal (1 / (2 * B) * t ^ (P - β - 1)) * V y) t) ∂μ := by
        rw [lintegral_lintegral_swap hjm.aemeasurable]
        rfl
    _ ≤ ENNReal.ofReal P * ∫⁻ y,
        ENNReal.ofReal (1 / (2 * B) / (P - β) * B ^ (-(p₂ - 1))) * V y ^ p₂ ∂μ := by
        gcongr with y
        exact inner (V y)
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul hP.le]
        congr 2
        have hp21 : 0 < p₂ - 1 := by linarith
        rw [youngConst, ← Real.rpow_mul (by positivity), one_div_mul_cancel hP.ne', Real.rpow_one,
          ← hBdef, hPβ, show -(p₂ - 1) = -p₂ + 1 by ring, Real.rpow_add hB, Real.rpow_one]
        field_simp

omit [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
lemma weakBound_const_mul {F : G → ℝ≥0∞} {p A c : ℝ} (hc : 0 < c) (h : WeakBound μ p A F) :
    WeakBound μ p (c * A) (fun x => ENNReal.ofReal c * F x) := by
  intro t ht
  have h1 := h (t / c) (by positivity)
  rw [show c * A / t = A / (t / c) by field_simp]
  refine le_trans (measure_mono fun x hx => ?_) h1
  simp only [mem_ofPred_eq] at hx ⊢
  rw [ENNReal.ofReal_div_of_pos hc]
  exact ENNReal.div_lt_of_lt_mul' hx

/-- **Convolution with a kernel in a weak Lebesgue space.**  If `1 < p₁`, `1 < p₂`, `0 < P` and
`1/P + 1 = 1/p₁ + 1/p₂`, then `∫ (F ⋆ V)^P ≤ (C A)^P (∫ V^{p₂})^{P/p₂}` whenever the weak
quasi-norm of order `p₁` of `F` is at most `A`. -/
theorem weak_young {F V : G → ℝ≥0∞} (hF : Measurable F) (hV : Measurable V)
    {p₁ p₂ P A : ℝ} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P)
    (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂) (hA : 0 < A) (hFw : WeakBound μ p₁ A F) :
    ∫⁻ x, pconv μ F V x ^ P ∂μ ≤
      ENNReal.ofReal ((youngConst p₁ p₂ P * A) ^ P) * (∫⁻ y, V y ^ p₂ ∂μ) ^ (P / p₂) := by
  have hp₂ : 0 < p₂ := by linarith
  have hC := youngConst_pos h₁ h₂ hP
  set I := ∫⁻ y, V y ^ p₂ ∂μ with hI
  have hexp : 0 < P / p₂ := by positivity
  rcases eq_or_ne I 0 with h0 | h0
  · have hV0 : V =ᵐ[μ] 0 := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp₂.le hV.aemeasurable h0
    have : ∀ x, pconv μ F V x = 0 := by
      intro x
      unfold pconv
      rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
      filter_upwards [hV0] with y hy
      simp [hy]
    simp [this, ENNReal.zero_rpow_of_pos hP]
  rcases eq_or_ne I ⊤ with ht | ht
  · rw [ht, ENNReal.top_rpow_of_pos hexp, ENNReal.mul_top]
    · exact le_top
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  set N : ℝ := I.toReal ^ (1 / p₂) with hN
  have hI0 : 0 < I.toReal := ENNReal.toReal_pos h0 ht
  have hN0 : 0 < N := by positivity
  have hNp : N ^ p₂ = I.toReal := by
    rw [hN, ← Real.rpow_mul hI0.le, one_div_mul_cancel hp₂.ne', Real.rpow_one]
  have hNP : N ^ P = I.toReal ^ (P / p₂) := by
    rw [hN, ← Real.rpow_mul hI0.le]; congr 1; ring
  set F' : G → ℝ≥0∞ := fun x => ENNReal.ofReal A⁻¹ * F x with hF'
  set V' : G → ℝ≥0∞ := fun x => ENNReal.ofReal N⁻¹ * V x with hV'
  have w' : WeakBound μ p₁ 1 F' := by
    have := weakBound_const_mul (μ := μ) (inv_pos.2 hA) hFw
    rwa [inv_mul_cancel₀ hA.ne'] at this
  have n' : ∫⁻ y, V' y ^ p₂ ∂μ = 1 := by
    simp_rw [hV', ENNReal.mul_rpow_of_nonneg _ _ hp₂.le]
    rw [lintegral_const_mul _ (by fun_prop), ← hI,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₂.le, Real.inv_rpow hN0.le, hNp,
      ENNReal.ofReal_inv_of_pos hI0, ENNReal.ofReal_toReal ht, ENNReal.inv_mul_cancel h0 ht]
  have key := lintegral_pconv_rpow_le_one (μ := μ) (F := F') (V := V') (by fun_prop) (by fun_prop)
    h₁ h₂ hP hrel w' n'.le
  rw [n', mul_one] at key
  have hscale : ∀ x, pconv μ F V x = ENNReal.ofReal (A * N) * pconv μ F' V' x := by
    intro x
    unfold pconv
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have e1 : ENNReal.ofReal (A * N) * (ENNReal.ofReal A⁻¹ * ENNReal.ofReal N⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      congr 1; field_simp
    calc F (x - y) * V y = 1 * (F (x - y) * V y) := (one_mul _).symm
      _ = _ := by rw [← e1]; simp only [hF', hV']; ring
  simp_rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ hP.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le ENNReal.ofReal_ne_top)]
  calc _ ≤ ENNReal.ofReal (A * N) ^ P * ENNReal.ofReal (youngConst p₁ p₂ P ^ P) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hP.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_toReal ht, ENNReal.ofReal_rpow_of_nonneg hI0.le hexp.le, ← hNP,
        ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hA.le hN0.le,
        Real.mul_rpow hC.le hA.le]
      congr 1; ring

/-- The exponent relation forces `p₂ < P` once `p₁ > 1`. -/
lemma exponent_gap {p₁ p₂ P : ℝ} (h₁ : 1 < p₁) (h₂ : 0 < p₂) (hP : 0 < P)
    (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂) : p₂ < P := by
  have : 1 / p₁ < 1 := by rw [div_lt_one (by linarith)]; exact h₁
  exact (one_div_lt_one_div hP h₂).1 (by linarith)

end Convolution

end WeakGammaColouredRiesz
