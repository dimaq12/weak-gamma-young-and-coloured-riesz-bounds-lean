import WeakGammaColouredRiesz.CriticalEquation

/-!
# Gaussian series with values in `L^q` and the weak `γ`-Young inequality

For independent standard Gaussian variables `γ_i` the moment `E ‖∑ γ_i Φ_i‖_{L^q}^q` equals the
`q`-th absolute moment of a standard Gaussian variable times `∫ (∑ Φ_i²)^{q/2}`.  Combined with
Bessel's inequality and the convolution inequality this gives the `γ`-Young inequality of Agresti,
Germ and Veraar for the operator `h ↦ K ⋆ (g h)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace WeakGammaColouredRiesz

/-! ### Gaussian sums -/

/-- A family of independent standard Gaussian random variables. -/
structure IsGaussianFamily {Ω ι : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) (γ : ι → Ω → ℝ) :
    Prop where
  meas : ∀ i, Measurable (γ i)
  law : ∀ i, HasLaw (γ i) (gaussianReal 0 1) Pr
  indep : iIndepFun γ Pr

/-- Independent standard Gaussian families of any size exist. -/
theorem exists_isGaussianFamily (ι : Type) :
    ∃ Pr : Measure (ι → ℝ), IsProbabilityMeasure Pr ∧ IsGaussianFamily Pr fun (i : ι) ω => ω i := by
  refine ⟨Measure.infinitePi fun _ : ι => gaussianReal 0 1, inferInstance,
    ⟨fun i => measurable_pi_apply i, fun i => ?_, ?_⟩⟩
  · exact (measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i).hasLaw
  · exact iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id

/-- The absolute moment of order `q` of a standard Gaussian variable. -/
noncomputable def gaussMoment (q : ℝ) : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ q ∂(gaussianReal 0 1)

lemma gaussMoment_ne_top {q : ℝ} (hq : 0 < q) : gaussMoment q ≠ ⊤ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal q)
    ENNReal.ofReal_ne_top).eLpNorm_lt_top
  have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hq)
    ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hq.le] at this
  exact this.ne

lemma lintegral_gaussianReal_rpow {q : ℝ} (hq : 0 < q) (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ^ q ∂(gaussianReal 0 v) = gaussMoment q * (v : ℝ≥0∞) ^ (q / 2) := by
  have h1 : (gaussianReal 0 1).map (fun x => (√v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [← h1, lintegral_map (by fun_prop) (by fun_prop), gaussMoment,
    ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_comm]
  congr 1
  rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg v) (by norm_num), ENNReal.ofReal_coe_nnreal,
    ← ENNReal.rpow_mul]
  congr 1; ring

section Sums

variable {Ω ι : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {γ : ι → Ω → ℝ}

lemma hasLaw_gaussian_sum [IsProbabilityMeasure Pr] (hγ : IsGaussianFamily Pr γ) (a : ι → ℝ)
    (s : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ s, γ i ω * a i) (gaussianReal 0 (∑ i ∈ s, ‖a i‖₊ ^ 2)) Pr := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ => rfl)
  | insert i s hi ih =>
    have hind : iIndepFun (fun j ω => γ j ω * a j) Pr :=
      hγ.indep.comp (fun j x => x * a j) fun j => by fun_prop
    have h1 := hind.indepFun_finsetSum_of_notMem (fun j => (hγ.meas j).mul_const _) hi
    have h2 : HasLaw (fun ω => γ i ω * a i) (gaussianReal 0 (‖a i‖₊ ^ 2)) Pr := by
      have := gaussianReal_mul_const (hγ.law i) (a i)
      convert this using 2
      · simp
      · ext; simp
    have hsum : (∑ j ∈ s, fun ω => γ j ω * a j) = fun ω => ∑ j ∈ s, γ j ω * a j := by
      ext ω; simp
    rw [hsum] at h1
    refine ⟨(Finset.measurable_sum _ fun j _ => (hγ.meas j).mul_const _).aemeasurable, ?_⟩
    have h3 := gaussianReal_add_gaussianReal_of_indepFun h1.symm h2 ih
    rw [zero_add] at h3
    rw [Finset.sum_insert hi, ← h3]
    congr 1
    ext ω
    simp [Finset.sum_insert hi]

lemma lintegral_gaussian_sum [IsProbabilityMeasure Pr] (hγ : IsGaussianFamily Pr γ) (a : ι → ℝ)
    (s : Finset ι) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ‖∑ i ∈ s, γ i ω * a i‖ₑ ^ q ∂Pr =
      gaussMoment q * ENNReal.ofReal (∑ i ∈ s, a i ^ 2) ^ (q / 2) := by
  have h := (hasLaw_gaussian_sum hγ a s).lintegral_comp (f := fun x : ℝ => ‖x‖ₑ ^ q)
    (by fun_prop)
  rw [h, lintegral_gaussianReal_rpow hq]
  congr 2
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- `E ‖∑_{i ∈ s} γ_i Φ_i‖_{L^q}^q`. -/
noncomputable def seriesMoment (Pr : Measure Ω) (μ : Measure G) (γ : ι → Ω → ℝ) (Φ : ι → G → ℝ)
    (q : ℝ) (s : Finset ι) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ x, ‖∑ i ∈ s, γ i ω * Φ i x‖ₑ ^ q ∂μ ∂Pr

/-- The square function identity for Gaussian sums in `L^q`. -/
theorem seriesMoment_eq [IsProbabilityMeasure Pr] [SFinite μ] (hγ : IsGaussianFamily Pr γ)
    {Φ : ι → G → ℝ} (hΦ : ∀ i, Measurable (Φ i)) {q : ℝ} (hq : 0 < q) (s : Finset ι) :
    seriesMoment Pr μ γ Φ q s =
      gaussMoment q * ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, Φ i x ^ 2) ^ (q / 2) ∂μ := by
  have hm : Measurable fun z : Ω × G => ‖∑ i ∈ s, γ i z.1 * Φ i z.2‖ₑ ^ q := by
    have : Measurable fun z : Ω × G => ∑ i ∈ s, γ i z.1 * Φ i z.2 :=
      Finset.measurable_sum _ fun i _ =>
        ((hγ.meas i).comp measurable_fst).mul ((hΦ i).comp measurable_snd)
    fun_prop
  unfold seriesMoment
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_gaussian_sum hγ _ s hq]
  rw [lintegral_const_mul' _ _ (gaussMoment_ne_top hq)]

/-- The Gaussian series `∑ γ_i Φ_i` has all its partial sums bounded by `B` in the sense of the
`q`-th moment of the `L^q` norm, and its partial sums form a Cauchy net. -/
structure SeriesBound (Pr : Measure Ω) (μ : Measure G) (γ : ι → Ω → ℝ) (Φ : ι → G → ℝ)
    (q : ℝ) (B : ℝ≥0∞) : Prop where
  bound : ∀ s, seriesMoment Pr μ γ Φ q s ≤ B
  cauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : Finset ι, ∀ s, Disjoint s s₀ → seriesMoment Pr μ γ Φ q s ≤ ε

/-- A pointwise bound for the square function gives a bound for the series, and its convergence. -/
theorem seriesBound_of_squareFunction [Countable ι] [IsProbabilityMeasure Pr] [SFinite μ]
    (hγ : IsGaussianFamily Pr γ) {Φ : ι → G → ℝ} (hΦ : ∀ i, Measurable (Φ i)) {q : ℝ} (hq : 0 < q)
    {M : G → ℝ≥0∞} (hM : Measurable M)
    (hpt : ∀ x (s : Finset ι), ENNReal.ofReal (∑ i ∈ s, Φ i x ^ 2) ≤ M x)
    (hfin : ∫⁻ x, M x ^ (q / 2) ∂μ ≠ ⊤) :
    SeriesBound Pr μ γ Φ q (gaussMoment q * ∫⁻ x, M x ^ (q / 2) ∂μ) := by
  classical
  have hq2 : 0 < q / 2 := by positivity
  refine ⟨fun s => ?_, fun ε hε => ?_⟩
  · rw [seriesMoment_eq hγ hΦ hq]
    gcongr with x
    exact hpt x s
  · set T : Finset ι → G → ℝ≥0∞ := fun t x =>
      ∑' i : {i // i ∉ t}, ENNReal.ofReal (Φ i x ^ 2) with hT
    have hTm : ∀ t, Measurable (T t) := fun t => by
      simp only [hT, tsum_eq_iSup_sum]
      exact Measurable.iSup fun s => Finset.measurable_sum _ fun i _ =>
        ((hΦ i).pow_const 2).ennreal_ofReal
    have hsumofReal : ∀ x (s : Finset ι), ENNReal.ofReal (∑ i ∈ s, Φ i x ^ 2) =
        ∑ i ∈ s, ENNReal.ofReal (Φ i x ^ 2) := fun x s =>
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
    have htot : ∀ x, ∑' i, ENNReal.ofReal (Φ i x ^ 2) ≤ M x := fun x => by
      rw [tsum_eq_iSup_sum]
      exact iSup_le fun s => by rw [← hsumofReal]; exact hpt x s
    have hTM : ∀ t x, T t x ≤ M x := fun t x =>
      (tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun i => ENNReal.ofReal (Φ i x ^ 2))).trans (htot x)
    have hae : ∀ᵐ x ∂μ, M x < ⊤ := by
      filter_upwards [ae_lt_top (hM.pow_const _) hfin] with x hx
      by_contra hcon
      rw [not_lt, top_le_iff] at hcon
      rw [hcon, ENNReal.top_rpow_of_pos hq2] at hx
      exact lt_irrefl _ hx
    have hlim : Tendsto (fun t => ∫⁻ x, T t x ^ (q / 2) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence (fun x => M x ^ (q / 2))
        (Eventually.of_forall fun t => (hTm t).pow_const _)
        (Eventually.of_forall fun t => Eventually.of_forall fun x =>
          ENNReal.rpow_le_rpow (hTM t x) hq2.le) hfin ?_
      filter_upwards [hae] with x hx
      have h1 := ENNReal.tendsto_tsum_compl_atTop_zero
        (f := fun i => ENNReal.ofReal (Φ i x ^ 2)) (ne_top_of_le_ne_top hx.ne (htot x))
      have h2 := (ENNReal.continuous_rpow_const (y := q / 2)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hq2] at h2
      exact h2.comp h1
    rw [lintegral_zero] at hlim
    have hlim2 := ENNReal.Tendsto.const_mul hlim (Or.inr (gaussMoment_ne_top hq))
    rw [mul_zero] at hlim2
    obtain ⟨t, ht⟩ := (hlim2.eventually (gt_mem_nhds hε)).exists
    refine ⟨t, fun s hs => le_trans ?_ ht.le⟩
    rw [seriesMoment_eq hγ hΦ hq]
    gcongr with x
    rw [hsumofReal]
    have hs' : ∀ i ∈ s, i ∉ t := fun i hi hit => Finset.disjoint_left.1 hs hi hit
    calc ∑ i ∈ s, ENNReal.ofReal (Φ i x ^ 2)
        = ∑ i ∈ s.subtype (fun i => i ∉ t), ENNReal.ofReal (Φ i x ^ 2) :=
          (Finset.sum_subtype_of_mem (fun i => ENNReal.ofReal (Φ i x ^ 2)) hs').symm
      _ ≤ T t x := by
          simp only [hT, tsum_eq_iSup_sum]
          exact le_iSup (fun u : Finset {i // i ∉ t} => ∑ i ∈ u, ENNReal.ofReal (Φ i x ^ 2)) _

end Sums

/-! ### Bessel's inequality -/

section Bessel

variable {G ι : Type*} [MeasurableSpace G] {μ : Measure G}

lemma memLp_two_of_lintegral {v : G → ℝ} (hv : Measurable v) (h : ∫⁻ y, ‖v y‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤) :
    MemLp v 2 μ := by
  change eLpNorm v 2 μ < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hv.aestronglyMeasurable]
  simpa using h.lt_top

lemma ofReal_norm_toLp_sq {v : G → ℝ} (hv : MemLp v 2 μ) :
    ENNReal.ofReal (‖hv.toLp v‖ ^ 2) = ∫⁻ y, ‖v y‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hv.eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

lemma inner_toLp_eq {v : G → ℝ} (hv : MemLp v 2 μ) (f : Lp ℝ 2 μ) :
    inner ℝ f (hv.toLp v) = ∫ y, v y * f y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with y hy
  rw [hy]
  simp [mul_comm]

/-- Bessel's inequality for the integrals `∫ v f_i`. -/
lemma bessel {f : ι → Lp ℝ 2 μ} (hf : Orthonormal ℝ f) {v : G → ℝ} (hv : Measurable v)
    (s : Finset ι) :
    ENNReal.ofReal (∑ i ∈ s, (∫ y, v y * f i y ∂μ) ^ 2) ≤ ∫⁻ y, ‖v y‖ₑ ^ (2 : ℝ) ∂μ := by
  rcases eq_or_ne (∫⁻ y, ‖v y‖ₑ ^ (2 : ℝ) ∂μ) ⊤ with h | h
  · rw [h]; exact le_top
  have hv2 := memLp_two_of_lintegral hv h
  rw [← ofReal_norm_toLp_sq hv2]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (hf.sum_inner_products_le (x := hv2.toLp v) (s := s))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_toLp_eq hv2, Real.norm_eq_abs, sq_abs]

/-- Parseval's identity for the integrals `∫ v b_i`. -/
lemma parseval (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {v : G → ℝ} (hv : Measurable v)
    (h : ∫⁻ y, ‖v y‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤) :
    ∑' i, ENNReal.ofReal ((∫ y, v y * b i y ∂μ) ^ 2) = ∫⁻ y, ‖v y‖ₑ ^ (2 : ℝ) ∂μ := by
  have hv2 := memLp_two_of_lintegral hv h
  rw [← ofReal_norm_toLp_sq hv2]
  have h1 := b.hasSum_inner_mul_inner (hv2.toLp v) (hv2.toLp v)
  have h2 : HasSum (fun i => (∫ y, v y * b i y ∂μ) ^ 2) (‖hv2.toLp v‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    convert h1 using 2 with i
    rw [real_inner_comm (b i), inner_toLp_eq hv2, sq]
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h2.summable]

end Bessel

/-! ### The operator `h ↦ K ⋆ (g h)` -/

section Operator

variable {G ι : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G}

/-- The function `K ⋆ (g h)`. -/
noncomputable def youngOp (μ : Measure G) (K g h : G → ℝ) (x : G) : ℝ :=
  ∫ y, K (x - y) * g y * h y ∂μ

lemma youngOp_eq_intOp (K g h : G → ℝ) : youngOp μ K g h = intOp μ K fun y => g y * h y := by
  ext x; simp only [youngOp, intOp, mul_assoc]

lemma measurable_youngOp [SFinite μ] {K g : G → ℝ} (hK : Measurable K) (hg : Measurable g)
    (f : Lp ℝ 2 μ) : Measurable (youngOp μ K g f) := by
  rw [youngOp_eq_intOp]
  exact (stronglyMeasurable_intOp hK (hg.mul (Lp.stronglyMeasurable f).measurable)).measurable

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma weakBound_rpow {F : G → ℝ≥0∞} {p A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (h : WeakBound μ p A F) :
    WeakBound μ (p / c) (A ^ c) fun x => F x ^ c := by
  intro t ht
  have h1 := h (t ^ (1 / c)) (by positivity)
  refine le_trans (measure_mono fun x hx => ?_) (h1.trans (le_of_eq ?_))
  · simp only [mem_ofPred_eq] at hx ⊢
    rw [← ENNReal.rpow_lt_rpow_iff hc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hc.le,
      ← Real.rpow_mul ht.le, one_div_mul_cancel hc.ne', Real.rpow_one]
    exact hx
  · congr 1
    rw [Real.div_rpow hA (by positivity), ← Real.rpow_mul ht.le, Real.div_rpow (by positivity) ht.le,
      ← Real.rpow_mul hA]
    congr 2 <;> field_simp

variable [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {γ : ι → Ω → ℝ}

/-- The common last step: a pointwise bound of the square function by
`c (|K|^p ⋆ |g|^p)^{2/p}` is integrated by means of the convolution inequality. -/
theorem seriesBound_of_pconv [Countable ι] (hγ : IsGaussianFamily Pr γ) {Φ : ι → G → ℝ}
    (hΦ : ∀ i, Measurable (Φ i)) {K g : G → ℝ} (hK : Measurable K) (hg : Measurable g)
    {p r η q A c : ℝ} (hp : 0 < p) (hpr : p < r) (hpη : p < η) (hq : 0 < q) (hA : 0 < A)
    (hc : 0 ≤ c) (hrel : 1 / q + 1 / p = 1 / r + 1 / η)
    (hKw : WeakBound μ r A fun x => ‖K x‖ₑ) (hgη : ∫⁻ y, ‖g y‖ₑ ^ η ∂μ ≠ ⊤)
    (hpt : ∀ x (s : Finset ι), ENNReal.ofReal (∑ i ∈ s, Φ i x ^ 2) ≤
      ENNReal.ofReal c * pconv μ (fun y => ‖K y‖ₑ ^ p) (fun y => ‖g y‖ₑ ^ p) x ^ (2 / p)) :
    SeriesBound Pr μ γ Φ q (gaussMoment q *
      (ENNReal.ofReal (c ^ (q / 2) * (youngConst (r / p) (η / p) (q / p) * A ^ p) ^ (q / p)) *
        (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η))) := by
  have hr : 0 < r := hp.trans hpr
  have hη : 0 < η := hp.trans hpη
  have hq2 : 0 < q / 2 := by positivity
  have hmK : Measurable fun y => ‖K y‖ₑ ^ p := by fun_prop
  have hmg : Measurable fun y => ‖g y‖ₑ ^ p := by fun_prop
  have h₁ : 1 < r / p := by rwa [lt_div_iff₀ hp, one_mul]
  have h₂ : 1 < η / p := by rwa [lt_div_iff₀ hp, one_mul]
  have hC := youngConst_pos (P := q / p) h₁ h₂ (by positivity)
  have hrel' : 1 / (q / p) + 1 = 1 / (r / p) + 1 / (η / p) := by
    have : p * (1 / q + 1 / p) = p * (1 / r + 1 / η) := by rw [hrel]
    rw [one_div_div, one_div_div, one_div_div]
    calc p / q + 1 = p * (1 / q + 1 / p) := by field_simp
      _ = _ := by rw [this]; ring
  have hy := weak_young (μ := μ) hmK hmg h₁ h₂ (by positivity : 0 < q / p) hrel'
    (by positivity : 0 < A ^ p) (weakBound_rpow hp hA.le hKw)
  have hgp : ∫⁻ y, (‖g y‖ₑ ^ p) ^ (η / p) ∂μ = ∫⁻ y, ‖g y‖ₑ ^ η ∂μ := by
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  rw [hgp, show q / p / (η / p) = q / η by field_simp] at hy
  have hbd : ∫⁻ x, (ENNReal.ofReal c *
      pconv μ (fun y => ‖K y‖ₑ ^ p) (fun y => ‖g y‖ₑ ^ p) x ^ (2 / p)) ^ (q / 2) ∂μ ≤
      ENNReal.ofReal (c ^ (q / 2) * (youngConst (r / p) (η / p) (q / p) * A ^ p) ^ (q / p)) *
        (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η) := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq2.le, ← ENNReal.rpow_mul]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq2.le ENNReal.ofReal_ne_top),
      show 2 / p * (q / 2) = q / p by field_simp, ENNReal.ofReal_mul (by positivity), mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg hc hq2.le]
    gcongr
  have hfin : ENNReal.ofReal (c ^ (q / 2) *
      (youngConst (r / p) (η / p) (q / p) * A ^ p) ^ (q / p)) *
        (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hgη)
  have hmp := measurable_pconv (μ := μ) hmK hmg
  have key := seriesBound_of_squareFunction (μ := μ) hγ hΦ hq
    (M := fun x => ENNReal.ofReal c *
      pconv μ (fun y => ‖K y‖ₑ ^ p) (fun y => ‖g y‖ₑ ^ p) x ^ (2 / p)) (by fun_prop) hpt
    (ne_top_of_le_ne_top hfin hbd)
  exact ⟨fun s => (key.bound s).trans (by gcongr), key.cauchy⟩

lemma pconv_two_eq (K g : G → ℝ) (x : G) :
    pconv μ (fun y => ‖K y‖ₑ ^ (2 : ℝ)) (fun y => ‖g y‖ₑ ^ (2 : ℝ)) x =
      ∫⁻ y, ‖K (x - y) * g y‖ₑ ^ (2 : ℝ) ∂μ := by
  unfold pconv
  refine lintegral_congr fun y => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- **The weak `γ`-Young inequality** (Agresti, Germ and Veraar) for `h ↦ K ⋆ (g h)`: if
`2 < r`, `2 < η`, `0 < q` and `1/q + 1/2 = 1/r + 1/η`, then for every orthonormal family in `L²` the
Gaussian series `∑ γ_i K ⋆ (g f_i)` converges in `L^q`, with an explicit bound. -/
theorem weak_gamma_young [Countable ι] (hγ : IsGaussianFamily Pr γ) {f : ι → Lp ℝ 2 μ}
    (hf : Orthonormal ℝ f) {K g : G → ℝ} (hK : Measurable K) (hg : Measurable g) {r η q A : ℝ}
    (hr : 2 < r) (hη : 2 < η) (hq : 0 < q) (hA : 0 < A) (hrel : 1 / q + 1 / 2 = 1 / r + 1 / η)
    (hKw : WeakBound μ r A fun x => ‖K x‖ₑ) (hgη : ∫⁻ y, ‖g y‖ₑ ^ η ∂μ ≠ ⊤) :
    SeriesBound Pr μ γ (fun i => youngOp μ K g (f i)) q (gaussMoment q *
      (ENNReal.ofReal ((youngConst (r / 2) (η / 2) (q / 2) * A ^ (2 : ℝ)) ^ (q / 2)) *
        (∫⁻ y, ‖g y‖ₑ ^ η ∂μ) ^ (q / η))) := by
  have h := seriesBound_of_pconv (μ := μ) hγ (fun i => measurable_youngOp hK hg (f i)) hK hg
    (c := 1) two_pos hr hη hq hA zero_le_one hrel hKw hgη (fun x s => ?_)
  · simpa using h
  · rw [ENNReal.ofReal_one, one_mul, div_self two_ne_zero, ENNReal.rpow_one, pconv_two_eq]
    exact bessel hf (v := fun y => K (x - y) * g y) (by fun_prop) s

/-- For an orthonormal basis the supremum of the moments of the partial sums is exactly the
square function norm.  Thus the convolution inequality for `(K², g²)` is equivalent to the
`γ`-radonifying estimate. -/
theorem iSup_seriesMoment_eq [Countable ι] (hγ : IsGaussianFamily Pr γ)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {K g : G → ℝ} (hK : Measurable K) (hg : Measurable g)
    {q : ℝ} (hq : 0 < q)
    (hfin : ∫⁻ x, pconv μ (fun y => ‖K y‖ₑ ^ (2 : ℝ)) (fun y => ‖g y‖ₑ ^ (2 : ℝ)) x ^ (q / 2) ∂μ ≠ ⊤) :
    ⨆ s, seriesMoment Pr μ γ (fun i => youngOp μ K g (b i)) q s = gaussMoment q *
      ∫⁻ x, pconv μ (fun y => ‖K y‖ₑ ^ (2 : ℝ)) (fun y => ‖g y‖ₑ ^ (2 : ℝ)) x ^ (q / 2) ∂μ := by
  classical
  have hq2 : 0 < q / 2 := by positivity
  have hΦ : ∀ i, Measurable (youngOp μ K g (b i)) := fun i => measurable_youngOp hK hg (b i)
  simp_rw [seriesMoment_eq hγ hΦ hq]
  rw [← ENNReal.mul_iSup, ← lintegral_iSup_directed]
  · congr 1
    have hm : Measurable (pconv μ (fun y => ‖K y‖ₑ ^ (2 : ℝ)) (fun y => ‖g y‖ₑ ^ (2 : ℝ))) :=
      measurable_pconv (by fun_prop) (by fun_prop)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top (hm.pow_const _) hfin] with x hx
    have hxt : pconv μ (fun y => ‖K y‖ₑ ^ (2 : ℝ)) (fun y => ‖g y‖ₑ ^ (2 : ℝ)) x ≠ ⊤ := by
      intro hcon
      rw [hcon, ENNReal.top_rpow_of_pos hq2] at hx
      exact lt_irrefl _ hx
    rw [pconv_two_eq] at hxt ⊢
    rw [← parseval b (v := fun y => K (x - y) * g y) (by fun_prop) hxt, tsum_eq_iSup_sum]
    have h1 := (ENNReal.orderIsoRpow (q / 2) hq2).map_iSup fun s : Finset ι =>
      ∑ i ∈ s, ENNReal.ofReal ((∫ y, K (x - y) * g y * b i y ∂μ) ^ 2)
    simp only [ENNReal.orderIsoRpow_apply] at h1
    rw [h1]
    refine iSup_congr fun s => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    rfl
  · intro s
    have : Measurable fun x => ∑ i ∈ s, youngOp μ K g (b i) x ^ 2 :=
      Finset.measurable_sum _ fun i _ => (hΦ i).pow_const 2
    exact (this.ennreal_ofReal.pow_const _).aemeasurable
  · refine Monotone.directed_le fun s t hst x => ?_
    dsimp only
    gcongr

end Operator

end WeakGammaColouredRiesz
