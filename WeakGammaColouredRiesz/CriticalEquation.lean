import WeakGammaColouredRiesz.Kernels

/-!
# A fixed-point theorem in a critical norm, and a nonlinear integral equation

The abstract theorem is the contraction principle for `u = a + N u`, where the Lipschitz constant of
`N` on a ball is a positive power of its radius.  It is applied to `u = 1_E (a + K ⋆ f(u))` in
`L^P`, where `K` belongs to a weak Lebesgue space, the estimates being proved by means of the
convolution inequality.  For the heat kernel on space-time this is the deterministic semilinear heat
equation in integrated form.
-/

open MeasureTheory Set Metric Module Filter Topology
open scoped ENNReal

namespace WeakGammaColouredRiesz

section Abstract

variable {Z : Type*} [NormedAddCommGroup Z] [CompleteSpace Z]

/-- The contraction principle for `u = a + N u` when the Lipschitz constant of `N` is homogeneous of
degree `h - 1 > 0`.  The solution lies in every closed set which contains `0` and is invariant under
`v ↦ a + N v`. -/
theorem critical_fixedPoint {N : Z → Z} {M h ρ : ℝ} (hh : 1 < h) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (h0 : N 0 = 0)
    (hN : ∀ u v, ‖N u - N v‖ ≤ M * (‖u‖ ^ (h - 1) + ‖v‖ ^ (h - 1)) * ‖u - v‖)
    (hsmall : 4 * M * ρ ^ (h - 1) ≤ 1) {a : Z} (ha : ‖a‖ ≤ ρ / 2) :
    ∃ u, ‖u‖ ≤ ρ ∧ u = a + N u ∧ (∀ v, ‖v‖ ≤ ρ → v = a + N v → v = u) ∧
      ∀ C : Set Z, IsClosed C → 0 ∈ C → (∀ v ∈ C, a + N v ∈ C) → u ∈ C := by
  have hh1 : 0 < h - 1 := by linarith
  have lip : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖N u - N v‖ ≤ 1 / 2 * ‖u - v‖ := by
    intro u v hu hv
    refine (hN u v).trans ?_
    have e1 : ‖u‖ ^ (h - 1) ≤ ρ ^ (h - 1) := Real.rpow_le_rpow (norm_nonneg _) hu hh1.le
    have e2 : ‖v‖ ^ (h - 1) ≤ ρ ^ (h - 1) := Real.rpow_le_rpow (norm_nonneg _) hv hh1.le
    have e3 : M * (‖u‖ ^ (h - 1) + ‖v‖ ^ (h - 1)) ≤ M * (ρ ^ (h - 1) + ρ ^ (h - 1)) := by gcongr
    have : M * (‖u‖ ^ (h - 1) + ‖v‖ ^ (h - 1)) ≤ 1 / 2 := by linarith
    gcongr
  have uniq : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → u = a + N u → v = a + N v → v = u := by
    intro u v hu hv eu ev
    have h1 := lip v u hv hu
    have h2 : v - u = N v - N u := by
      conv_lhs => rw [eu, ev]
      abel
    rw [← h2] at h1
    have : ‖v - u‖ ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have ex : ∀ C : Set Z, IsClosed C → 0 ∈ C → (∀ v ∈ C, a + N v ∈ C) →
      ∃ u ∈ C, ‖u‖ ≤ ρ ∧ u = a + N u := by
    intro C hC h0C hinv
    set s : Set Z := closedBall 0 ρ ∩ C with hs
    have hsc : IsComplete s := (isClosed_closedBall.inter hC).isComplete
    have hmaps : MapsTo (fun v => a + N v) s s := by
      rintro v ⟨hv, hvC⟩
      refine ⟨?_, hinv v hvC⟩
      rw [mem_closedBall_zero_iff] at hv ⊢
      have h1 := lip v 0 hv (by simpa using hρ.le)
      rw [h0, sub_zero, sub_zero] at h1
      calc ‖a + N v‖ ≤ ‖a‖ + ‖N v‖ := norm_add_le _ _
        _ ≤ ρ := by linarith
    have hcon : ContractingWith (1 / 2) (hmaps.restrict (fun v => a + N v) s s) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      rintro ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
      rw [mem_closedBall_zero_iff] at hu hv
      have h1 := lip u v hu hv
      simpa [Subtype.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub] using h1
    obtain ⟨u, hus, hfix, -⟩ := hcon.exists_fixedPoint' hsc hmaps
      (x := 0) ⟨by simpa using hρ.le, h0C⟩ (edist_ne_top _ _)
    exact ⟨u, hus.2, by simpa using hus.1, hfix.symm⟩
  obtain ⟨u, -, hu, eu⟩ := ex univ isClosed_univ (mem_univ _) (fun _ _ => mem_univ _)
  refine ⟨u, hu, eu, fun v hv ev => uniq u v hu hv eu ev, fun C hC h0C hinv => ?_⟩
  obtain ⟨w, hwC, hw, ew⟩ := ex C hC h0C hinv
  rwa [uniq u w hu hw eu ew] at hwC

end Abstract

/-- The nonlinearity vanishes at zero and is Lipschitz with a constant of growth `|u|^{h-1}`. -/
structure PowerLipschitz (f : ℝ → ℝ) (L h : ℝ) : Prop where
  zero : f 0 = 0
  lip : ∀ u v, |f u - f v| ≤ L * (|u| ^ (h - 1) + |v| ^ (h - 1)) * |u - v|

lemma PowerLipschitz.continuous {f : ℝ → ℝ} {L h : ℝ} (hf : PowerLipschitz f L h) (hh : 1 < h) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun u : ℝ => L * (|u| ^ (h - 1) + |v| ^ (h - 1)) * |u - v| := by
    have : Continuous fun u : ℝ => |u| ^ (h - 1) :=
      continuous_abs.rpow_const fun _ => Or.inr (by linarith)
    fun_prop
  have := hc.tendsto v
  simp only [sub_self, abs_zero, mul_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) (fun u => hf.lip u v) this

lemma rpow_sub_rpow_le {a b h : ℝ} (hh : 1 ≤ h) (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ h - b ^ h ≤ h * a ^ (h - 1) * (a - b) := by
  rcases eq_or_lt_of_le (hb.trans hba) with h0 | ha
  · have : b = 0 := by linarith
    subst this; rw [← h0]; simp
  have h1 := one_add_mul_self_le_rpow_one_add (s := b / a - 1) (by
    have : 0 ≤ b / a := by positivity
    linarith) hh
  rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb ha.le, le_div_iff₀ (by positivity)] at h1
  have h2 : a ^ h = a ^ (h - 1) * a := by
    conv_rhs => rw [← Real.rpow_one a, ← Real.rpow_mul ha.le, one_mul]
    rw [← Real.rpow_add ha]; congr 1; ring
  have h3 : h * (b / a - 1) * a ^ h = - (h * a ^ (h - 1) * (a - b)) := by
    rw [h2]; field_simp; ring
  linarith [h1, h3, show (1 + h * (b / a - 1)) * a ^ h = a ^ h + h * (b / a - 1) * a ^ h by ring]

/-- The function `|u|^h` satisfies the hypothesis with `L = h`. -/
theorem powerLipschitz_abs_rpow {h : ℝ} (hh : 1 < h) : PowerLipschitz (fun u => |u| ^ h) h h := by
  refine ⟨by simp [show h ≠ 0 by linarith], ?_⟩
  have key : ∀ u v : ℝ, |v| ≤ |u| →
      |(|u| ^ h - |v| ^ h)| ≤ h * (|u| ^ (h - 1) + |v| ^ (h - 1)) * |u - v| := by
    intro u v huv
    have hn : 0 ≤ |v| ^ (h - 1) := by positivity
    rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (abs_nonneg _) huv (by linarith)))]
    refine (rpow_sub_rpow_le hh.le (abs_nonneg v) huv).trans ?_
    have : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
    have h0 : 0 ≤ |u| - |v| := by linarith
    gcongr
    linarith
  intro u v
  rcases le_total |v| |u| with h' | h'
  · exact key u v h'
  · have := key v u h'
    rw [abs_sub_comm, abs_sub_comm u v, add_comm (|u| ^ (h - 1))]
    exact this

section Integral

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G}

/-- The integral operator with convolution kernel `K`. -/
noncomputable def intOp (μ : Measure G) (K w : G → ℝ) (x : G) : ℝ := ∫ y, K (x - y) * w y ∂μ

lemma enorm_intOp_le (K w : G → ℝ) (x : G) :
    ‖intOp μ K w x‖ₑ ≤ pconv μ (fun x => ‖K x‖ₑ) (fun x => ‖w x‖ₑ) x := by
  unfold intOp pconv
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp_rw [eNorm_mul]

variable [SFinite μ]

lemma pconv_congr [μ.IsAddLeftInvariant] {F V V' : G → ℝ≥0∞} (h : V =ᵐ[μ] V') (x : G) :
    pconv μ F V x = pconv μ F V' x := by
  unfold pconv
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

lemma stronglyMeasurable_intOp {K w : G → ℝ} (hK : Measurable K) (hw : Measurable w) :
    StronglyMeasurable (intOp μ K w) := by
  unfold intOp
  exact StronglyMeasurable.integral_prod_right' (f := fun z : G × G => K (z.1 - z.2) * w z.2)
    (Measurable.stronglyMeasurable (by fun_prop))

variable [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The convolution inequality for real functions. -/
theorem lintegral_enorm_intOp_le {K w : G → ℝ} (hK : Measurable K) (hw : Measurable w)
    {p₁ p₂ P A : ℝ} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P)
    (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂) (hA : 0 < A)
    (hKw : WeakBound μ p₁ A (fun x => ‖K x‖ₑ)) :
    ∫⁻ x, ‖intOp μ K w x‖ₑ ^ P ∂μ ≤
      ENNReal.ofReal ((youngConst p₁ p₂ P * A) ^ P) * (∫⁻ y, ‖w y‖ₑ ^ p₂ ∂μ) ^ (P / p₂) :=
  (lintegral_mono fun x => ENNReal.rpow_le_rpow (enorm_intOp_le K w x) hP.le).trans
    (weak_young (by fun_prop) (by fun_prop) h₁ h₂ hP hrel hA hKw)

/-- For `w ∈ L^{p₂}` the integral defining the operator converges absolutely almost everywhere. -/
lemma ae_integrable_intOp {K w : G → ℝ} (hK : Measurable K) (hw : Measurable w)
    {p₁ p₂ P A : ℝ} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P)
    (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂) (hA : 0 < A)
    (hKw : WeakBound μ p₁ A (fun x => ‖K x‖ₑ)) (hwp : ∫⁻ y, ‖w y‖ₑ ^ p₂ ∂μ ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x - y) * w y) μ := by
  have hfin : ∫⁻ x, pconv μ (fun x => ‖K x‖ₑ) (fun x => ‖w x‖ₑ) x ^ P ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (weak_young (by fun_prop) (by fun_prop) h₁ h₂ hP hrel hA hKw)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hwp)
  have hm : Measurable (pconv μ (fun x => ‖K x‖ₑ) (fun x => ‖w x‖ₑ)) :=
    measurable_pconv (by fun_prop) (by fun_prop)
  filter_upwards [ae_lt_top (hm.pow_const P) hfin] with x hx
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have : pconv μ (fun x => ‖K x‖ₑ) (fun x => ‖w x‖ₑ) x < ⊤ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos hP] at hx
    exact lt_irrefl _ hx
  simpa [pconv, eNorm_mul] using this

lemma eLpNorm_intOp_le {K w : G → ℝ} (hK : Measurable K) (hw : Measurable w)
    {p₁ p₂ P A : ℝ} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (hP : 0 < P)
    (hrel : 1 / P + 1 = 1 / p₁ + 1 / p₂) (hA : 0 < A)
    (hKw : WeakBound μ p₁ A (fun x => ‖K x‖ₑ)) :
    eLpNorm (intOp μ K w) (ENNReal.ofReal P) μ ≤
      ENNReal.ofReal (youngConst p₁ p₂ P * A) * eLpNorm w (ENNReal.ofReal p₂) μ := by
  have hp₂ : 0 < p₂ := by linarith
  have hC := youngConst_pos h₁ h₂ hP
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hP) ENNReal.ofReal_ne_top
      (stronglyMeasurable_intOp hK hw).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp₂) ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable, ENNReal.toReal_ofReal hP.le, ENNReal.toReal_ofReal hp₂.le]
  calc _ ≤ (ENNReal.ofReal ((youngConst p₁ p₂ P * A) ^ P) *
        (∫⁻ y, ‖w y‖ₑ ^ p₂ ∂μ) ^ (P / p₂)) ^ (1 / P) := by
        gcongr
        exact lintegral_enorm_intOp_le hK hw h₁ h₂ hP hrel hA hKw
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hP.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hP.ne', ENNReal.rpow_one]
        congr 2; field_simp

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] in
/-- Hölder's inequality for the nonlinearity: `L^P → L^{P/h}`. -/
lemma eLpNorm_nonlinearity_sub_le {f : ℝ → ℝ} {L h P : ℝ} (hL : 0 ≤ L) (hh : 1 < h) (hhP : h < P)
    (hf : PowerLipschitz f L h) {u v : G → ℝ} (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x => f (u x) - f (v x)) (ENNReal.ofReal (P / h)) μ ≤
      ENNReal.ofReal L * (eLpNorm u (ENNReal.ofReal P) μ ^ (h - 1) +
        eLpNorm v (ENNReal.ofReal P) μ ^ (h - 1)) * eLpNorm (u - v) (ENNReal.ofReal P) μ := by
  have hh1 : 0 < h - 1 := by linarith
  have hh0 : 0 < h := by linarith
  have hP : 0 < P := by linarith
  have hfc := hf.continuous hh
  have hφ : ∀ w : G → ℝ, AEStronglyMeasurable w μ →
      AEStronglyMeasurable (fun x => ‖w x‖ ^ (h - 1)) μ := fun w hw =>
    (continuous_id.rpow_const fun _ => Or.inr hh1.le).comp_aestronglyMeasurable hw.norm
  set φ : G → ℝ := (fun x => ‖u x‖ ^ (h - 1)) + fun x => ‖v x‖ ^ (h - 1) with hφdef
  have hφm : AEStronglyMeasurable φ μ := (hφ u hu).add (hφ v hv)
  have pw : ∀ w : G → ℝ, AEStronglyMeasurable w μ →
      eLpNorm (fun x => ‖w x‖ ^ (h - 1)) (ENNReal.ofReal (P / (h - 1))) μ =
        eLpNorm w (ENNReal.ofReal P) μ ^ (h - 1) := by
    intro w hw
    rw [eLpNorm_norm_rpow w hw hh1, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hh1.ne']
  have : ENNReal.HolderTriple (ENNReal.ofReal (P / (h - 1))) (ENNReal.ofReal P)
      (ENNReal.ofReal (P / h)) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hP,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
    congr 1; field_simp; ring
  calc _ ≤ eLpNorm (L • (φ • (u - v))) (ENNReal.ofReal (P / h)) μ := by
        refine eLpNorm_mono_ae ((hfc.comp_aestronglyMeasurable hu).sub
          (hfc.comp_aestronglyMeasurable hv)) (Eventually.of_forall fun x => ?_)
        have h1 := hf.lip (u x) (v x)
        have h2 : 0 ≤ ‖u x‖ ^ (h - 1) + ‖v x‖ ^ (h - 1) := by positivity
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hφdef, Pi.add_apply, Pi.sub_apply,
          Pi.mul_apply, Pi.smul_apply']
        rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg h2, ← mul_assoc]
        exact h1
    _ = ENNReal.ofReal L * eLpNorm (φ • (u - v)) (ENNReal.ofReal (P / h)) μ := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hL]
    _ ≤ ENNReal.ofReal L * (eLpNorm φ (ENNReal.ofReal (P / (h - 1))) μ *
          eLpNorm (u - v) (ENNReal.ofReal P) μ) := by
        gcongr
        exact eLpNorm_smul_le_mul_eLpNorm hφm (hu.sub hv)
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        rw [← pw u hu, ← pw v hv]
        refine eLpNorm_add_le ?_
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ hh1]; linarith

/-- **A critical integral equation.**  Let `K` have weak quasi-norm of order `p₁ > 1` at most `A`,
let `f` be power Lipschitz of order `h > 1` with constant `L`, and let `h < P` satisfy
`1/P + 1 = 1/p₁ + h/P`.  Then for every measurable set `E` and every `a ∈ L^P` whose norm on `E` is at
most `ρ/2`, where `4 C A L ρ^{h-1} ≤ 1`, the equation `u = 1_E (a + ∫ K(x-y) f(u(y)) dy)` has exactly
one solution in the ball of radius `ρ` of `L^P`.  The solution is nonnegative if `a`, `K` and `f` on
`[0, ∞)` are. -/
theorem critical_integral_equation {K : G → ℝ} (hK : Measurable K) {f : ℝ → ℝ} {p₁ P A L h ρ : ℝ}
    (h₁ : 1 < p₁) (hh : 1 < h) (hhP : h < P) (hrel : 1 / P + 1 = 1 / p₁ + h / P) (hA : 0 < A)
    (hKw : WeakBound μ p₁ A (fun x => ‖K x‖ₑ)) (hL : 0 ≤ L) (hf : PowerLipschitz f L h)
    (hρ : 0 < ρ) (hsmall : 4 * (youngConst p₁ (P / h) P * A * L) * ρ ^ (h - 1) ≤ 1)
    {E : Set G} (hE : MeasurableSet E) [Fact (1 ≤ ENNReal.ofReal P)]
    (a : Lp ℝ (ENNReal.ofReal P) μ)
    (ha : eLpNorm (E.indicator a) (ENNReal.ofReal P) μ ≤ ENNReal.ofReal (ρ / 2)) :
    ∃ u : Lp ℝ (ENNReal.ofReal P) μ, ‖u‖ ≤ ρ ∧
      (u =ᵐ[μ] E.indicator fun x => a x + ∫ y, K (x - y) * f (u y) ∂μ) ∧
      (∀ v : Lp ℝ (ENNReal.ofReal P) μ, ‖v‖ ≤ ρ →
        (v =ᵐ[μ] E.indicator fun x => a x + ∫ y, K (x - y) * f (v y) ∂μ) → v = u) ∧
      ((0 ≤ a) → (∀ x, 0 ≤ K x) → (∀ s, 0 ≤ s → 0 ≤ f s) → 0 ≤ u) := by
  have hP : 0 < P := by linarith
  have hh0 : 0 < h := by linarith
  have h₂ : 1 < P / h := by rw [lt_div_iff₀ hh0]; linarith
  have hrel' : 1 / P + 1 = 1 / p₁ + 1 / (P / h) := by rw [one_div_div]; exact hrel
  have hC := youngConst_pos h₁ h₂ hP
  set C := youngConst p₁ (P / h) P with hCdef
  have hfc := hf.continuous hh
  have um : ∀ u : Lp ℝ (ENNReal.ofReal P) μ, Measurable u := fun u =>
    (Lp.stronglyMeasurable u).measurable
  have fm : ∀ u : Lp ℝ (ENNReal.ofReal P) μ, Measurable fun x => f (u x) := fun u =>
    hfc.measurable.comp (um u)
  have um' : ∀ u : Lp ℝ (ENNReal.ofReal P) μ, AEStronglyMeasurable u μ := fun u =>
    Lp.aestronglyMeasurable u
  -- `f ∘ u ∈ L^{P/h}`
  have fmem : ∀ u : Lp ℝ (ENNReal.ofReal P) μ,
      eLpNorm (fun x => f (u x)) (ENNReal.ofReal (P / h)) μ < ⊤ := by
    intro u
    have h1 := eLpNorm_nonlinearity_sub_le (μ := μ) hL hh hhP hf (um' u)
      (aestronglyMeasurable_const (b := (0 : ℝ)))
    simp only [hf.zero, sub_zero] at h1
    refine lt_of_le_of_lt h1 ?_
    have hu := (Lp.memLp u).eLpNorm_lt_top
    have h2 : eLpNorm (⇑u - fun _ => (0 : ℝ)) (ENNReal.ofReal P) μ < ⊤ := by
      have : (⇑u - fun _ => (0 : ℝ)) = ⇑u := by ext; simp
      rwa [this]
    have h3 : eLpNorm (fun _ : G => (0 : ℝ)) (ENNReal.ofReal P) μ < ⊤ := by simp
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.rpow_lt_top_of_nonneg (by linarith) hu.ne,
        ENNReal.rpow_lt_top_of_nonneg (by linarith) h3.ne⟩)) h2
  have fint : ∀ u : Lp ℝ (ENNReal.ofReal P) μ, ∫⁻ y, ‖f (u y)‖ₑ ^ (P / h) ∂μ ≠ ⊤ := by
    intro u
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using by linarith)
      ENNReal.ofReal_ne_top (fmem u)
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    exact this.ne
  have Tm : ∀ u : Lp ℝ (ENNReal.ofReal P) μ, StronglyMeasurable (intOp μ K fun y => f (u y)) :=
    fun u => stronglyMeasurable_intOp hK (fm u)
  have Tmem : ∀ u : Lp ℝ (ENNReal.ofReal P) μ,
      MemLp (E.indicator (intOp μ K fun y => f (u y))) (ENNReal.ofReal P) μ := by
    intro u
    refine MemLp.indicator hE.nullMeasurableSet (lt_of_le_of_lt
      (eLpNorm_intOp_le hK (fm u) h₁ h₂ hP hrel' hA hKw) ?_)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fmem u)
  set N : Lp ℝ (ENNReal.ofReal P) μ → Lp ℝ (ENNReal.ofReal P) μ := fun u => (Tmem u).toLp _ with hN
  have Nae : ∀ u, N u =ᵐ[μ] E.indicator (intOp μ K fun y => f (u y)) := fun u => (Tmem u).coeFn_toLp
  have N0 : N 0 = 0 := by
    apply Lp.ext
    have hz : (fun y => f ((0 : Lp ℝ (ENNReal.ofReal P) μ) y)) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal P) μ] with y hy
      rw [hy]; exact hf.zero
    filter_upwards [Nae 0, Lp.coeFn_zero ℝ (ENNReal.ofReal P) μ] with x hx h0
    rw [hx, h0]
    have this : intOp μ K (fun y => f ((0 : Lp ℝ (ENNReal.ofReal P) μ) y)) x = 0 := by
      unfold intOp
      rw [integral_congr_ae (g := fun _ => 0)]
      · simp
      · filter_upwards [hz] with y hy
        rw [hy, mul_zero]
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]; exact this
    · rw [indicator_of_notMem hxE]; rfl
  have Nlip : ∀ u v, ‖N u - N v‖ ≤
      C * A * L * (‖u‖ ^ (h - 1) + ‖v‖ ^ (h - 1)) * ‖u - v‖ := by
    intro u v
    have e1 : ⇑(N u - N v) =ᵐ[μ] E.indicator (intOp μ K fun y => f (u y) - f (v y)) := by
      filter_upwards [Lp.coeFn_sub (N u) (N v), Nae u, Nae v,
        ae_integrable_intOp hK (fm u) h₁ h₂ hP hrel' hA hKw (fint u),
        ae_integrable_intOp hK (fm v) h₁ h₂ hP hrel' hA hKw (fint v)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3]
      by_cases hxE : x ∈ E
      · simp only [indicator_of_mem hxE, intOp]
        rw [← integral_sub h4 h5]
        simp_rw [mul_sub]
      · simp [hxE]
    have e2 : eLpNorm (N u - N v : Lp ℝ (ENNReal.ofReal P) μ) (ENNReal.ofReal P) μ ≤
        ENNReal.ofReal (C * A * L * (‖u‖ ^ (h - 1) + ‖v‖ ^ (h - 1)) * ‖u - v‖) := by
      rw [eLpNorm_congr_ae e1]
      refine (eLpNorm_indicator_le _ hE.nullMeasurableSet).trans ?_
      refine (eLpNorm_intOp_le hK ((fm u).sub (fm v)) h₁ h₂ hP hrel' hA hKw).trans ?_
      have hh1 : 0 ≤ h - 1 := by linarith
      calc _ ≤ ENNReal.ofReal (C * A) * (ENNReal.ofReal L *
            (eLpNorm u (ENNReal.ofReal P) μ ^ (h - 1) + eLpNorm v (ENNReal.ofReal P) μ ^ (h - 1)) *
            eLpNorm (⇑u - ⇑v) (ENNReal.ofReal P) μ) := by
            gcongr
            exact eLpNorm_nonlinearity_sub_le hL hh hhP hf (um' u) (um' v)
        _ = _ := by
            have n1 : ∀ w : Lp ℝ (ENNReal.ofReal P) μ,
                eLpNorm w (ENNReal.ofReal P) μ = ENNReal.ofReal ‖w‖ := fun w => by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp w).eLpNorm_ne_top]
            rw [← eLpNorm_congr_ae (Lp.coeFn_sub u v), n1, n1, n1,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hh1,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hh1,
              ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hL,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) e2
  have amem : MemLp (E.indicator a) (ENNReal.ofReal P) μ :=
    (Lp.memLp a).indicator hE.nullMeasurableSet
  set a' : Lp ℝ (ENNReal.ofReal P) μ := amem.toLp _ with ha'
  have ha'n : ‖a'‖ ≤ ρ / 2 := by
    rw [ha', Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ha
  have eqv : ∀ u : Lp ℝ (ENNReal.ofReal P) μ, u = a' + N u ↔
      (u =ᵐ[μ] E.indicator fun x => a x + ∫ y, K (x - y) * f (u y) ∂μ) := by
    intro u
    have h1 : ⇑(a' + N u) =ᵐ[μ] E.indicator fun x => a x + ∫ y, K (x - y) * f (u y) ∂μ := by
      filter_upwards [Lp.coeFn_add a' (N u), Nae u, amem.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, ha', h3]
      by_cases hxE : x ∈ E <;> simp [hxE, intOp]
    constructor
    · intro h
      have h2 : ⇑u =ᵐ[μ] ⇑(a' + N u) := by rw [← h]
      exact h2.trans h1
    · intro h
      exact Lp.ext (h.trans h1.symm)
  obtain ⟨u, hu, eu, huniq, hinv⟩ := critical_fixedPoint hh (by positivity) hρ N0 Nlip hsmall ha'n
  refine ⟨u, hu, (eqv u).1 eu, fun v hv ev => huniq v hv ((eqv v).2 ev), ?_⟩
  intro ha0 hK0 hf0
  refine hinv {v | 0 ≤ v} isClosed_nonneg (by simp) fun v hv => ?_
  have hv' : 0 ≤ᵐ[μ] v := (Lp.coeFn_nonneg v).2 hv
  have ha0' : 0 ≤ᵐ[μ] a := (Lp.coeFn_nonneg a).2 ha0
  have n1 : (0 : Lp ℝ (ENNReal.ofReal P) μ) ≤ a' := by
    refine (Lp.coeFn_nonneg _).1 ?_
    filter_upwards [amem.coeFn_toLp, ha0'] with x h1 h2
    rw [ha', h1]
    show (0 : ℝ) ≤ E.indicator (⇑a) x
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]; exact h2
    · exact (indicator_of_notMem hxE _).ge
  have n2 : (0 : Lp ℝ (ENNReal.ofReal P) μ) ≤ N v := by
    refine (Lp.coeFn_nonneg _).1 ?_
    filter_upwards [Nae v] with x h1
    rw [h1]
    refine indicator_nonneg (fun _ _ => ?_) x
    unfold intOp
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv'] with y hy
    exact mul_nonneg (hK0 _) (hf0 _ hy)
  exact add_nonneg n1 n2

end Integral

section Heat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The critical integrability exponent on space-time, `P = (d+2)(h-1)/2`. -/
noncomputable def criticalExponent (d h : ℝ) : ℝ := (d + 2) * (h - 1) / 2

lemma lt_criticalExponent {d h : ℝ} (hd : 0 < d) (hh : 1 + 2 / d < h) :
    h < criticalExponent d h := by
  have h1 : 2 / d < h - 1 := by linarith
  rw [div_lt_iff₀ hd] at h1
  unfold criticalExponent
  linarith

lemma criticalExponent_relation {d h : ℝ} (hd : 0 < d) (hh : 1 < h) :
    1 / criticalExponent d h + 1 = 1 / ((d + 2) / d) + h / criticalExponent d h := by
  have : 0 < h - 1 := by linarith
  unfold criticalExponent
  field_simp; ring

/-- The constant of the convolution inequality for the heat kernel in the critical space. -/
noncomputable def heatYoungConst (h : ℝ) : ℝ :=
  youngConst (((finrank ℝ E : ℝ) + 2) / finrank ℝ E) (criticalExponent (finrank ℝ E) h / h)
    (criticalExponent (finrank ℝ E) h) * heatConst μ

/-- **The semilinear heat equation in integrated form, in the critical space**
`L^P(ℝ × E)`, `P = (d+2)(h-1)/2`, for `h > 1 + 2/d`.  Here `D` is any measurable subset of
space-time; `D = (0,T) × E` and `D = (0,∞) × E` are the cases of interest. -/
theorem heat_equation_critical (hd : 0 < finrank ℝ E) {f : ℝ → ℝ} {L h ρ : ℝ}
    (hh : 1 + 2 / (finrank ℝ E : ℝ) < h) (hL : 0 ≤ L) (hf : PowerLipschitz f L h) (hρ : 0 < ρ)
    (hsmall : 4 * (heatYoungConst μ h * L) * ρ ^ (h - 1) ≤ 1) {D : Set (ℝ × E)}
    (hD : MeasurableSet D) [Fact (1 ≤ ENNReal.ofReal (criticalExponent (finrank ℝ E) h))]
    (a : Lp ℝ (ENNReal.ofReal (criticalExponent (finrank ℝ E) h)) ((volume : Measure ℝ).prod μ))
    (ha : eLpNorm (D.indicator a) (ENNReal.ofReal (criticalExponent (finrank ℝ E) h))
      ((volume : Measure ℝ).prod μ) ≤ ENNReal.ofReal (ρ / 2)) :
    ∃ u : Lp ℝ (ENNReal.ofReal (criticalExponent (finrank ℝ E) h)) ((volume : Measure ℝ).prod μ),
      ‖u‖ ≤ ρ ∧
      (u =ᵐ[(volume : Measure ℝ).prod μ] D.indicator fun z =>
        a z + ∫ y, heatKernel E (z - y) * f (u y) ∂((volume : Measure ℝ).prod μ)) ∧
      (∀ v : Lp ℝ (ENNReal.ofReal (criticalExponent (finrank ℝ E) h))
          ((volume : Measure ℝ).prod μ), ‖v‖ ≤ ρ →
        (v =ᵐ[(volume : Measure ℝ).prod μ] D.indicator fun z =>
          a z + ∫ y, heatKernel E (z - y) * f (v y) ∂((volume : Measure ℝ).prod μ)) → v = u) ∧
      ((0 ≤ a) → (∀ s, 0 ≤ s → 0 ≤ f s) → 0 ≤ u) := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have h1 : 1 < h := by have : 0 < 2 / (finrank ℝ E : ℝ) := by positivity
                        linarith
  have hKw : WeakBound ((volume : Measure ℝ).prod μ) (((finrank ℝ E : ℝ) + 2) / finrank ℝ E)
      (heatConst μ) (fun z => ‖heatKernel E z‖ₑ) := by
    have := weakBound_heatKernel μ hd
    simpa only [Real.eNorm_of_nonneg (heatKernel_nonneg _)] using this
  obtain ⟨u, hu, eu, hun, hpos⟩ := critical_integral_equation measurable_heatKernel
    (by rw [lt_div_iff₀ hd']; linarith) h1 (lt_criticalExponent hd' hh)
    (criticalExponent_relation hd' h1) (heatConst_pos μ hd) hKw hL hf hρ hsmall hD a ha
  exact ⟨u, hu, eu, hun, fun h0 hf0 => hpos h0 heatKernel_nonneg hf0⟩

/-- Local existence for data of arbitrary size: the norm of `a` over `(0,T) × E` is small for small
`T`. -/
theorem heat_equation_local (hd : 0 < finrank ℝ E) {f : ℝ → ℝ} {L h ρ : ℝ}
    (hh : 1 + 2 / (finrank ℝ E : ℝ) < h) (hL : 0 ≤ L) (hf : PowerLipschitz f L h) (hρ : 0 < ρ)
    (hsmall : 4 * (heatYoungConst μ h * L) * ρ ^ (h - 1) ≤ 1)
    [Fact (1 ≤ ENNReal.ofReal (criticalExponent (finrank ℝ E) h))]
    (a : Lp ℝ (ENNReal.ofReal (criticalExponent (finrank ℝ E) h)) ((volume : Measure ℝ).prod μ)) :
    ∃ T > 0, ∃ u : Lp ℝ (ENNReal.ofReal (criticalExponent (finrank ℝ E) h))
        ((volume : Measure ℝ).prod μ),
      ‖u‖ ≤ ρ ∧
      (u =ᵐ[(volume : Measure ℝ).prod μ] (Ioo 0 T ×ˢ univ).indicator fun z =>
        a z + ∫ y, heatKernel E (z - y) * f (u y) ∂((volume : Measure ℝ).prod μ)) ∧
      (∀ v : Lp ℝ (ENNReal.ofReal (criticalExponent (finrank ℝ E) h))
          ((volume : Measure ℝ).prod μ), ‖v‖ ≤ ρ →
        (v =ᵐ[(volume : Measure ℝ).prod μ] (Ioo 0 T ×ˢ univ).indicator fun z =>
          a z + ∫ y, heatKernel E (z - y) * f (v y) ∂((volume : Measure ℝ).prod μ)) → v = u) ∧
      ((0 ≤ a) → (∀ s, 0 ≤ s → 0 ≤ f s) → 0 ≤ u) := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have hP1 : (1 : ℝ) ≤ (criticalExponent (finrank ℝ E) h) := by
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (criticalExponent (finrank ℝ E) h) := Fact.out
    rwa [ENNReal.one_le_ofReal] at this
  have hP0 : 0 < (criticalExponent (finrank ℝ E) h) := by linarith
  set S : ℕ → Set (ℝ × E) := fun n => Ioo 0 (1 / ((n : ℝ) + 1)) ×ˢ univ with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_Ioo.prod MeasurableSet.univ
  have ham : Measurable a := (Lp.stronglyMeasurable a).measurable
  set m := ((volume : Measure ℝ).prod μ).withDensity fun z => ‖a z‖ₑ ^ (criticalExponent (finrank ℝ E) h) with hm
  have hfin : ∫⁻ z, ‖a z‖ₑ ^ (criticalExponent (finrank ℝ E) h) ∂((volume : Measure ℝ).prod μ) ≠ ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hP0)
      ENNReal.ofReal_ne_top (Lp.memLp a).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hP0.le] at this
    exact this.ne
  have hlim : Tendsto (m ∘ S) atTop (𝓝 (m (⋂ n, S n))) := by
    refine tendsto_measure_iInter_atTop (fun n => (hSm n).nullMeasurableSet) ?_ ⟨0, ?_⟩
    · intro i j hij
      refine prod_mono (Ioo_subset_Ioo_right ?_) le_rfl
      gcongr
    · rw [hm, withDensity_apply _ (hSm 0)]
      exact ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
  have hempty : ⋂ n, S n = ∅ := by
    ext z
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hz : 0 < z.1
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
      exact ⟨n, fun hcon => absurd hcon.1.2 (not_lt.2 hn.le)⟩
    · exact ⟨0, fun hcon => hz hcon.1.1⟩
  rw [hempty, measure_empty] at hlim
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal ((ρ / 2) ^ (criticalExponent (finrank ℝ E) h)) := by simpa using by positivity
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  refine heat_equation_critical μ hd hh hL hf hρ hsmall (hSm n) a ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hP0) ENNReal.ofReal_ne_top
    (ham.indicator (hSm n)).aestronglyMeasurable, ENNReal.toReal_ofReal hP0.le]
  have e1 : ∫⁻ z, ‖(S n).indicator a z‖ₑ ^ (criticalExponent (finrank ℝ E) h) ∂((volume : Measure ℝ).prod μ) = m (S n) := by
    rw [hm, withDensity_apply _ (hSm n), ← lintegral_indicator (hSm n)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S n <;> simp [hz, hP0]
  rw [e1]
  calc _ ≤ ENNReal.ofReal ((ρ / 2) ^ (criticalExponent (finrank ℝ E) h)) ^ (1 / (criticalExponent (finrank ℝ E) h)) := by gcongr; exact hn.le
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hP0.ne', Real.rpow_one]

end Heat

end WeakGammaColouredRiesz
