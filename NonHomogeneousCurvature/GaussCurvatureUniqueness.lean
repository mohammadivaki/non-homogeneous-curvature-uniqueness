/-
  Uniqueness of solutions to non-homogeneous Gauss curvature problems (Theorem 1.2),
  the isotropic Orlicz-Minkowski problem, and the isotropic $L_p$-Gaussian-Minkowski
  problem for $p \ge 1$ (Corollary 1.3, with no sign assumption on $h$ when $p = 1$ or
  $\partial_1\varphi = 0$), from Mohammad N. Ivaki, *Uniqueness of solutions to a class
  of non-homogeneous curvature problems* (`arXiv:2307.06252`).
-/
import NonHomogeneousCurvature.HeintzeKarcherBridge

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold

namespace NonHomogeneousCurvature

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Hessian quadratic form of a smooth strictly convex body -/

section Helpers

lemma inner_mgradient_supportHessian_nonneg_of_isC2Plus {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) (x : Sph n) :
    0 ≤ ⟪TauCeti.sphereTangentEquiv (n := n) x
        (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x),
      supportHessian (K.innerSupportFun ∘ Subtype.val) x
        (TauCeti.sphereTangentEquiv (n := n) x
          (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x))⟫_ℝ := by
  let w := TauCeti.sphereTangentEquiv (n := n) x
    (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)
  change 0 ≤ ⟪w, supportHessian (K.innerSupportFun ∘ Subtype.val) x w⟫_ℝ
  rw [supportHessian_innerSupportFun, real_inner_comm, inner_tangentialHessian_eq]
  by_cases hw : w = 0
  · rw [hw]; simp
  · exact ((isC2Plus_iff.mp hK).2 x w hw).le

lemma inner_mgradient_supportHessian_pos_of_isC2Plus {n : ℕ} {K : ConvexBody (Euc n)}
    (hK : K.IsC2Plus) {x : Sph n}
    (hg : TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x ≠ 0) :
    0 < ⟪TauCeti.sphereTangentEquiv (n := n) x
        (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x),
      supportHessian (K.innerSupportFun ∘ Subtype.val) x
        (TauCeti.sphereTangentEquiv (n := n) x
          (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x))⟫_ℝ := by
  let w := TauCeti.sphereTangentEquiv (n := n) x
    (TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x)
  have hw : w ≠ 0 := by
    intro h0
    apply hg
    have h1 := congrArg (TauCeti.sphereTangentEquiv (n := n) x).symm h0
    simpa [w] using h1
  change 0 < ⟪w, supportHessian (K.innerSupportFun ∘ Subtype.val) x w⟫_ℝ
  rw [supportHessian_innerSupportFun, real_inner_comm, inner_tangentialHessian_eq]
  exact (isC2Plus_iff.mp hK).2 x w hw

lemma continuous_inner_mgradient_supportHessian {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    Continuous (fun x : Sph n ↦
      ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
        supportHessian u x
          (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ) := by
  have h2 := contDiffOn_homogExt hu
  have hv_cont : Continuous (fun x : Sph n ↦ euclidGrad u x - u x • x.1) :=
    (continuous_euclidGrad hu).sub (hu.continuous.smul continuous_subtypeVal)
  have hH_cont : Continuous (fun x : Sph n ↦ fderiv ℝ (gradient (homogExt u)) x.1) :=
    (continuousOn_fderiv_gradient h2).comp_continuous continuous_subtypeVal sphere_val_ne_zero
  refine ((hH_cont.clm_apply hv_cont).inner hv_cont).congr fun x ↦ ?_
  have hw : (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x) : Euc n) =
      euclidGrad u x - u x • x.1 := by
    have h1 := euclidGrad_eq_add_mgradient hu x
    exact eq_sub_of_add_eq' h1.symm
  change ⟪fderiv ℝ (gradient (homogExt u)) x.1 (euclidGrad u x - u x • x.1),
      euclidGrad u x - u x • x.1⟫_ℝ = _
  rw [← hw, ← inner_tangentialHessian_eq, real_inner_comm]
  rfl

end Helpers

/-! ### Section 2: Theorem 1.2 (`\label{Gauss1}`) — positive support and sign-free (`∂₁φ = 0`) cases -/

section Theorem12

/-- **Theorem 1.2 (`\label{Gauss1}`, positive support function `h > 0`)**:
Suppose `φ : (0, ∞) × (0, ∞) → ℝ` is `C¹` with `∂₁φ ≥ 0`, `∂₂φ ≥ 0`, and pointwise
`∂₁φ > 0 ∨ ∂₂φ > 0`. If `K` is a smooth, strictly convex body in `ℝ^{n+1}` (`n ≥ 1`) with
positive support function `h > 0` satisfying `φ(h, ‖Dh‖) · 𝒦 = 1` on `S^n`, then `K` is an
origin-centered Euclidean ball (so its boundary `∂K` is a rescaling of `S^n`). -/
theorem theorem_1_2_gauss_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (hh_pos : ∀ x : Sph n, 0 < K.innerSupportFun x.1)
    {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0))
    (hφ_d1 : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ t y) x)
    (hφ_d2 : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y)
    (hφ_strict : ∀ x y : ℝ, 0 < x → 0 < y →
      0 < deriv (fun t ↦ φ t y) x ∨ 0 < deriv (fun t ↦ φ x t) y)
    (heq : ∀ x : Sph n,
      φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖ * K.gaussCurvature x = 1) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let u : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) :=
    (isC2Plus_iff.mp hK.isC2Plus).1
  have hu2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u := contMDiff_comp_coe_sphere_of_contDiffOn hK2
  have hu1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u := hu2.of_le one_le_two
  have hDu_pos : ∀ x : Sph n, 0 < ‖euclidGrad u x‖ := fun x ↦
    norm_euclidGrad_pos_of_pos hu2 (hh_pos x)
  have hDu_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ ‖euclidGrad u x‖) :=
    contMDiff_norm_euclidGrad hu2 hDu_pos
  let f : Sph n → ℝ := fun x ↦ φ (u x) ‖euclidGrad u x‖
  have hf_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f := contMDiff_comp₂ hφ_c1 hu1 hDu_c1 hh_pos hDu_pos
  have hf_eq (x : Sph n) : f x = (K.gaussCurvature x)⁻¹ := by
    have h1 := heq x
    rw [← euclidGrad_innerSupportFun K x] at h1
    exact eq_inv_of_mul_eq_one_left h1
  -- Apply Lemma 3.2 and integrate by parts on `S^n`
  have hHK := heintzeKarcher_laplaceBeltrami_nonneg hn hK
  have hibp :
      ∫ x : Sph n, TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x / K.gaussCurvature x ∂σ =
        -∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ := by
    rw [← integral_mul_laplaceBeltrami_toSphere hf_c1 hu2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, mul_comm, hf_eq x]
  have hint_le :
      ∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x,
        TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ ≤ 0 := by
    linarith [hHK, hibp]
  -- Expand the integrand `F x = ∂₁φ · ‖∇u‖² + (∂₂φ / ‖Du‖) · ⟪∇u, A[u] ∇u⟫`
  let F : Sph n → ℝ := fun x ↦
    deriv (fun t ↦ φ t ‖euclidGrad u x‖) (u x) * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 +
      (deriv (fun t ↦ φ (u x) t) ‖euclidGrad u x‖ / ‖euclidGrad u x‖) *
        ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
          supportHessian u x
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ
  have hF_eq (x : Sph n) :
      ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ = F x := by
    have hmg := mgradient_comp₂ hφ_c1 ((hu1 x).mdifferentiableAt one_ne_zero)
      ((hDu_c1 x).mdifferentiableAt one_ne_zero) (hh_pos x) (hDu_pos x)
    have hnorm := norm_euclidGrad_mul_inner_mgradient_norm_euclidGrad_eq hu2 hDu_pos x
    have hinner_Du :
        ⟪TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ‖euclidGrad u y‖) x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ =
        ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
          supportHessian u x
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ /
          ‖euclidGrad u x‖ :=
      eq_div_of_mul_eq (hDu_pos x).ne' (by rw [mul_comm]; exact hnorm)
    dsimp only [F, f]
    rw [hmg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hinner_Du]
    ring
  have hF_cont : Continuous F := by
    have hd1_c := continuous_deriv_comp₂_fst hφ_c1 hu2.continuous hDu_c1.continuous hh_pos hDu_pos
    have hd2_c := continuous_deriv_comp₂_snd hφ_c1 hu2.continuous hDu_c1.continuous hh_pos hDu_pos
    exact (hd1_c.mul (TauCeti.Manifold.continuous_norm_sq_mgradient hu1)).add
      ((hd2_c.div hDu_c1.continuous fun x ↦ (hDu_pos x).ne').mul
        (continuous_inner_mgradient_supportHessian hu2))
  have hF_nn (x : Sph n) : 0 ≤ F x := add_nonneg
    (mul_nonneg (hφ_d1 (u x) ‖euclidGrad u x‖ (hh_pos x) (hDu_pos x)) (sq_nonneg _))
    (mul_nonneg
      (div_nonneg (hφ_d2 (u x) ‖euclidGrad u x‖ (hh_pos x) (hDu_pos x)) (hDu_pos x).le)
      (inner_mgradient_supportHessian_nonneg_of_isC2Plus hK.isC2Plus x))
  have hF_int_zero : ∫ x : Sph n, F x ∂σ = 0 := by
    have hge : 0 ≤ ∫ x : Sph n, F x ∂σ := integral_nonneg hF_nn
    have hle : ∫ x : Sph n, F x ∂σ ≤ 0 := by
      rwa [integral_congr_ae (.of_forall hF_eq)] at hint_le
    linarith
  have hF_zero : ∀ x : Sph n, F x = 0 := by
    have hae : F =ᵐ[σ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall hF_nn)
        (integrable_of_continuous_toSphere hF_cont)).mp hF_int_zero
    exact congrFun ((hF_cont.ae_eq_iff_eq σ continuous_zero).mp hae)
  -- Strict monotonicity forces `∇̄h ≡ 0` on `S^n`
  have hgrad_zero : ∀ x : Sph n, TauCeti.Manifold.mgradient (𝓡 n) u x = 0 := by
    intro x
    by_contra hne
    have hnorm_pos : 0 < ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hQ_pos := inner_mgradient_supportHessian_pos_of_isC2Plus hK.isC2Plus hne
    have ht1_nn : 0 ≤ deriv (fun t ↦ φ t ‖euclidGrad u x‖) (u x) *
        ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 :=
      mul_nonneg (hφ_d1 (u x) ‖euclidGrad u x‖ (hh_pos x) (hDu_pos x)) hnorm_pos.le
    have ht2_nn : 0 ≤ (deriv (fun t ↦ φ (u x) t) ‖euclidGrad u x‖ / ‖euclidGrad u x‖) *
        ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
          supportHessian u x
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ :=
      mul_nonneg
        (div_nonneg (hφ_d2 (u x) ‖euclidGrad u x‖ (hh_pos x) (hDu_pos x)) (hDu_pos x).le)
        hQ_pos.le
    have hF_pos : 0 < F x := by
      rcases hφ_strict (u x) ‖euclidGrad u x‖ (hh_pos x) (hDu_pos x) with hd1 | hd2
      · exact add_pos_of_pos_of_nonneg (mul_pos hd1 hnorm_pos) ht2_nn
      · exact add_pos_of_nonneg_of_pos ht1_nn (mul_pos (div_pos hd2 (hDu_pos x)) hQ_pos)
    linarith [hF_zero x]
  exact eq_closedBall_of_mgradient_innerSupportFun_eq_zero_of_isC2Plus hn hK.isC2Plus hgrad_zero

/-- **Theorem 1.2 (`\label{Gauss1}`, "Moreover, if `∂₁φ = 0`", no sign assumption on `h`)**:
If `φ : ℝ × (0, ∞) → ℝ` is `C¹` with `∂₁φ = 0` and `∂₂φ > 0` on `ℝ × (0, ∞)`, and `K` is any
smooth strictly convex body in `ℝ^{n+1}` (`n ≥ 1`) with `0 ∉ ∂K` (so `‖Dh‖ > 0` everywhere while
`h` may take negative values) satisfying `φ(h, ‖Dh‖) · 𝒦 = 1`, then `K` is an origin-centered
Euclidean ball. -/
theorem theorem_1_2_gauss_uniqueness_no_sign {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0_fr : (0 : Euc n) ∉ frontier (K : Set (Euc n)))
    {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ Ioi 0))
    (hφ_d1_zero : ∀ x y : ℝ, 0 < y → deriv (fun t ↦ φ t y) x = 0)
    (hφ_d2_pos : ∀ x y : ℝ, 0 < y → 0 < deriv (fun t ↦ φ x t) y)
    (heq : ∀ x : Sph n,
      φ (K.innerSupportFun x.1) ‖gradient K.innerSupportFun x.1‖ * K.gaussCurvature x = 1) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let u : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) :=
    (isC2Plus_iff.mp hK.isC2Plus).1
  have hu2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u := contMDiff_comp_coe_sphere_of_contDiffOn hK2
  have hDu_pos : ∀ x : Sph n, 0 < ‖euclidGrad u x‖ := fun x ↦ by
    rw [euclidGrad_innerSupportFun K x, norm_pos_iff]
    intro h0g
    exact h0_fr (h0g ▸ hK.isC2Plus.gradient_innerSupportFun_mem_frontier x)
  have hDu_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ ‖euclidGrad u x‖) :=
    contMDiff_norm_euclidGrad hu2 hDu_pos
  let ψ : ℝ → ℝ := fun y ↦ φ 0 y
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Ioi 0) :=
    hφ_c1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy ↦ ⟨trivial, hy⟩
  have hφ_indep : ∀ x y : ℝ, 0 < y → φ x y = ψ y := fun x y hy ↦ by
    have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (fun s ↦ φ s y) t := fun t ↦ by
      have hd : DifferentiableAt ℝ (Function.uncurry φ) (t, y) :=
        (hφ_c1.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          (show (t, y) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨trivial, hy⟩))).differentiableAt one_ne_zero
      exact hd.comp t (differentiableAt_id.prodMk (differentiableAt_const y))
    exact is_const_of_deriv_eq_zero hdiff (fun t ↦ hφ_d1_zero t y hy) x 0
  let f : Sph n → ℝ := fun x ↦ ψ ‖euclidGrad u x‖
  have hf_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f := fun x ↦
    (hψ_c1.contDiffAt (isOpen_Ioi.mem_nhds (hDu_pos x))).contMDiffAt.comp x (hDu_c1 x)
  have hf_eq (x : Sph n) : f x = (K.gaussCurvature x)⁻¹ := by
    have h1 := heq x
    rw [← euclidGrad_innerSupportFun K x, hφ_indep _ _ (hDu_pos x)] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hHK := heintzeKarcher_laplaceBeltrami_nonneg hn hK
  have hibp :
      ∫ x : Sph n, TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x / K.gaussCurvature x ∂σ =
        -∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ := by
    rw [← integral_mul_laplaceBeltrami_toSphere hf_c1 hu2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, mul_comm, hf_eq x]
  have hint_le :
      ∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x,
        TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ ≤ 0 := by
    linarith [hHK, hibp]
  let F : Sph n → ℝ := fun x ↦
    (deriv ψ ‖euclidGrad u x‖ / ‖euclidGrad u x‖) *
      ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
        supportHessian u x
          (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ
  have hF_eq (x : Sph n) :
      ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ = F x := by
    have hdiff : DifferentiableAt ℝ ψ ‖euclidGrad u x‖ :=
      (hψ_c1.contDiffAt (isOpen_Ioi.mem_nhds (hDu_pos x))).differentiableAt one_ne_zero
    have hmg : TauCeti.Manifold.mgradient (𝓡 n) (ψ ∘ fun y : Sph n ↦ ‖euclidGrad u y‖) x =
        deriv ψ ‖euclidGrad u x‖ •
          TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ‖euclidGrad u y‖) x :=
      TauCeti.Manifold.mgradient_comp_hasDerivAt hdiff.hasDerivAt
        ((hDu_c1 x).mdifferentiableAt one_ne_zero)
    have hnorm := norm_euclidGrad_mul_inner_mgradient_norm_euclidGrad_eq hu2 hDu_pos x
    have hinner :
        ⟪TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ‖euclidGrad u y‖) x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ =
        ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
          supportHessian u x
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ /
          ‖euclidGrad u x‖ :=
      eq_div_of_mul_eq (hDu_pos x).ne' (by rw [mul_comm]; exact hnorm)
    change ⟪TauCeti.Manifold.mgradient (𝓡 n) (ψ ∘ fun y : Sph n ↦ ‖euclidGrad u y‖) x,
      TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ = F x
    rw [hmg, real_inner_smul_left, hinner]
    dsimp only [F]
    ring
  have hderiv_cont : ContinuousOn (deriv ψ) (Ioi 0) :=
    ((hψ_c1.continuousOn_fderiv_of_isOpen isOpen_Ioi le_rfl).clm_apply
        (continuousOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ by simp
  have hF_cont : Continuous F :=
    ((hderiv_cont.comp_continuous hDu_c1.continuous hDu_pos).div hDu_c1.continuous
      fun x ↦ (hDu_pos x).ne').mul (continuous_inner_mgradient_supportHessian hu2)
  have hF_nn (x : Sph n) : 0 ≤ F x :=
    mul_nonneg (div_nonneg (hφ_d2_pos 0 _ (hDu_pos x)).le (hDu_pos x).le)
      (inner_mgradient_supportHessian_nonneg_of_isC2Plus hK.isC2Plus x)
  have hF_int_zero : ∫ x : Sph n, F x ∂σ = 0 := by
    have hge : 0 ≤ ∫ x : Sph n, F x ∂σ := integral_nonneg hF_nn
    have hle : ∫ x : Sph n, F x ∂σ ≤ 0 := by
      rwa [integral_congr_ae (.of_forall hF_eq)] at hint_le
    linarith
  have hF_zero : ∀ x : Sph n, F x = 0 := by
    have hae : F =ᵐ[σ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall hF_nn)
        (integrable_of_continuous_toSphere hF_cont)).mp hF_int_zero
    exact congrFun ((hF_cont.ae_eq_iff_eq σ continuous_zero).mp hae)
  have hgrad_zero : ∀ x : Sph n, TauCeti.Manifold.mgradient (𝓡 n) u x = 0 := by
    intro x
    by_contra hne
    have hpos : 0 < F x :=
      mul_pos (div_pos (hφ_d2_pos 0 _ (hDu_pos x)) (hDu_pos x))
        (inner_mgradient_supportHessian_pos_of_isC2Plus hK.isC2Plus hne)
    linarith [hF_zero x]
  exact eq_closedBall_of_mgradient_innerSupportFun_eq_zero_of_isC2Plus hn hK.isC2Plus hgrad_zero

end Theorem12

/-! ### Section 3: Isotropic Orlicz-Minkowski uniqueness & Corollary 1.3 ($L_p$-Gaussian-Minkowski) -/

section Corollaries

/-- **Isotropic Orlicz-Minkowski uniqueness** (`∂₂φ = 0` specialization of Theorem 1.2):
If `ψ : (0, ∞) → ℝ` is `C¹` with `ψ' > 0` on `(0, ∞)` and `K` is a smooth, strictly convex body
in `ℝ^{n+1}` (`n ≥ 1`) with positive support function `h > 0` satisfying `ψ(h) · 𝒦 = 1` on `S^n`,
then `K` is an origin-centered Euclidean ball. -/
theorem orlicz_minkowski_uniqueness {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (hh_pos : ∀ x : Sph n, 0 < K.innerSupportFun x.1)
    {ψ : ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Ioi 0))
    (hψ_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv ψ x)
    (heq : ∀ x : Sph n, ψ (K.innerSupportFun x.1) * K.gaussCurvature x = 1) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  let φ : ℝ → ℝ → ℝ := fun x _ ↦ ψ x
  have hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) :=
    hψ_c1.comp contDiffOn_fst fun p hp ↦ hp.1
  exact theorem_1_2_gauss_uniqueness hn hK hh_pos hφ_c1
    (fun x _ hx _ ↦ (hψ_deriv_pos x hx).le)
    (fun _ y _ _ ↦ by simp [φ])
    (fun x _ hx _ ↦ Or.inl (hψ_deriv_pos x hx))
    heq

/-- **Corollary 1.3 (`\label{lp gaussian}`, case `p > 1`)**:
Let `p > 1`, `c > 0`, and `K` be a smooth, strictly convex body in `ℝ^{n+1}` (`n ≥ 1`) with
`h > 0` satisfying `h^{p - 1} · exp(‖Dh‖² / 2) · 𝒦 = c` on `S^n`. Then `K` is an origin-centered
Euclidean ball (so `∂K` is a rescaling of `S^n`). -/
theorem corollary_1_3_lp_gaussian_minkowski_gt_one {n : ℕ} (hn : 1 ≤ n)
    {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (hh_pos : ∀ x : Sph n, 0 < K.innerSupportFun x.1)
    (heq : ∀ x : Sph n,
      (K.innerSupportFun x.1) ^ (p - 1) *
        Real.exp ((1 / 2 : ℝ) * ‖gradient K.innerSupportFun x.1‖ ^ 2) *
        K.gaussCurvature x = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  let φ : ℝ → ℝ → ℝ := fun x y ↦ c⁻¹ * (x ^ (p - 1) * Real.exp ((1 / 2 : ℝ) * y ^ 2))
  have hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) := by
    have hpow : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1 ^ (p - 1)) (Ioi 0 ×ˢ Ioi 0) := fun q hq ↦
      (Real.contDiffAt_rpow_const (Or.inl hq.1.ne')).comp q contDiffAt_fst |>.contDiffWithinAt
    have hexp : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp ((1 / 2 : ℝ) * q.2 ^ 2))
        (Ioi 0 ×ˢ Ioi 0) :=
      ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).exp)
    exact contDiffOn_const.mul (hpow.mul hexp)
  have hd1 (x y : ℝ) (hx : 0 < x) :
      deriv (fun t ↦ φ t y) x =
        c⁻¹ * (((p - 1) * x ^ (p - 1 - 1)) * Real.exp ((1 / 2 : ℝ) * y ^ 2)) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    exact ((h1.mul_const (Real.exp ((1 / 2 : ℝ) * y ^ 2))).const_mul c⁻¹).deriv
  have hd2 (x y : ℝ) :
      deriv (fun t ↦ φ x t) y =
        c⁻¹ * (x ^ (p - 1) * (Real.exp ((1 / 2 : ℝ) * y ^ 2) * y)) := by
    have harg : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) y y := by
      convert (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ) using 1; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t ^ 2))
        (Real.exp ((1 / 2 : ℝ) * y ^ 2) * y) y := harg.exp
    exact ((hexp.const_mul (x ^ (p - 1))).const_mul c⁻¹).deriv
  refine theorem_1_2_gauss_uniqueness hn hK hh_pos hφ_c1 ?_ ?_ ?_ ?_
  · intro x y hx _
    rw [hd1 x y hx]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    positivity
  · intro x y hx hy
    rw [hd2 x y]
    positivity
  · intro x y hx hy
    left
    rw [hd1 x y hx]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hxpow : 0 < x ^ (p - 1 - 1) := Real.rpow_pos_of_pos hx _
    positivity
  · intro x
    dsimp only [φ]
    rw [mul_assoc, heq x, inv_mul_cancel₀ hc.ne']

/-- **Corollary 1.3 (`\label{lp gaussian}`, case `p = 1`, no sign assumption on `h`)**:
Let `c > 0` and `K` be ANY smooth, strictly convex body in `ℝ^{n+1}` (`n ≥ 1`, with no assumption
on the sign of `h` or the position of `0` relative to `K`) satisfying
`exp(‖Dh‖² / 2) · 𝒦 = c` on `S^n`. Then `K` is an origin-centered Euclidean ball (so `∂K` is a
rescaling of `S^n`). Proved directly by integration by parts on `c⁻¹ · exp(‖Dh‖² / 2)`. -/
theorem corollary_1_3_lp_gaussian_minkowski_eq_one {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 < c)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (heq : ∀ x : Sph n,
      Real.exp ((1 / 2 : ℝ) * ‖gradient K.innerSupportFun x.1‖ ^ 2) * K.gaussCurvature x = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let u : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) :=
    (isC2Plus_iff.mp hK.isC2Plus).1
  have hu2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u := contMDiff_comp_coe_sphere_of_contDiffOn hK2
  let q : Sph n → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖euclidGrad u x‖ ^ 2
  have hq_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 q :=
    contMDiff_const.mul (contMDiff_norm_euclidGrad_sq hu2)
  let ψ : ℝ → ℝ := fun s ↦ c⁻¹ * Real.exp s
  let f : Sph n → ℝ := ψ ∘ q
  have hf_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f :=
    (contDiff_const.mul Real.contDiff_exp).contMDiff.comp hq_c1
  have hf_eq (x : Sph n) : f x = (K.gaussCurvature x)⁻¹ := by
    have h1 := heq x
    rw [← euclidGrad_innerSupportFun K x] at h1
    refine eq_inv_of_mul_eq_one_left ?_
    change c⁻¹ * Real.exp ((1 / 2 : ℝ) * ‖euclidGrad u x‖ ^ 2) * K.gaussCurvature x = 1
    rw [mul_assoc, h1, inv_mul_cancel₀ hc.ne']
  have hHK := heintzeKarcher_laplaceBeltrami_nonneg hn hK
  have hibp :
      ∫ x : Sph n, TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x / K.gaussCurvature x ∂σ =
        -∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ := by
    rw [← integral_mul_laplaceBeltrami_toSphere hf_c1 hu2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, mul_comm, hf_eq x]
  have hint_le :
      ∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x,
        TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ ≤ 0 := by
    linarith [hHK, hibp]
  let F : Sph n → ℝ := fun x ↦
    f x * ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
      supportHessian u x
        (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ
  have hF_eq (x : Sph n) :
      ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ = F x := by
    have hder : HasDerivAt ψ (f x) (q x) := (Real.hasDerivAt_exp (q x)).const_mul c⁻¹
    have hmg : TauCeti.Manifold.mgradient (𝓡 n) f x =
        f x • TauCeti.Manifold.mgradient (𝓡 n) q x :=
      TauCeti.Manifold.mgradient_comp_hasDerivAt hder ((hq_c1 x).mdifferentiableAt one_ne_zero)
    rw [hmg, real_inner_smul_left, inner_mgradient_half_norm_euclidGrad_sq_eq hu2 x]
  have hf_pos (x : Sph n) : 0 < f x := by
    change 0 < c⁻¹ * Real.exp (q x)
    positivity
  have hF_cont : Continuous F := hf_c1.continuous.mul (continuous_inner_mgradient_supportHessian hu2)
  have hF_nn (x : Sph n) : 0 ≤ F x :=
    mul_nonneg (hf_pos x).le (inner_mgradient_supportHessian_nonneg_of_isC2Plus hK.isC2Plus x)
  have hF_int_zero : ∫ x : Sph n, F x ∂σ = 0 := by
    have hge : 0 ≤ ∫ x : Sph n, F x ∂σ := integral_nonneg hF_nn
    have hle : ∫ x : Sph n, F x ∂σ ≤ 0 := by
      rwa [integral_congr_ae (.of_forall hF_eq)] at hint_le
    linarith
  have hF_zero : ∀ x : Sph n, F x = 0 := by
    have hae : F =ᵐ[σ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall hF_nn)
        (integrable_of_continuous_toSphere hF_cont)).mp hF_int_zero
    exact congrFun ((hF_cont.ae_eq_iff_eq σ continuous_zero).mp hae)
  have hgrad_zero : ∀ x : Sph n, TauCeti.Manifold.mgradient (𝓡 n) u x = 0 := by
    intro x
    by_contra hne
    have hpos : 0 < F x :=
      mul_pos (hf_pos x) (inner_mgradient_supportHessian_pos_of_isC2Plus hK.isC2Plus hne)
    linarith [hF_zero x]
  exact eq_closedBall_of_mgradient_innerSupportFun_eq_zero_of_isC2Plus hn hK.isC2Plus hgrad_zero

/-- **Unified Corollary 1.3 (`\label{lp gaussian}`, all `p ≥ 1`)**:
combines `p > 1` (with `h > 0`) and `p = 1` (with no sign assumption on `h`). -/
theorem corollary_1_3_lp_gaussian_minkowski {n : ℕ} (hn : 1 ≤ n)
    {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (hh_pos : 1 < p → ∀ x : Sph n, 0 < K.innerSupportFun x.1)
    (heq : ∀ x : Sph n,
      (K.innerSupportFun x.1) ^ (p - 1) *
        Real.exp ((1 / 2 : ℝ) * ‖gradient K.innerSupportFun x.1‖ ^ 2) *
        K.gaussCurvature x = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  rcases hp.lt_or_eq with hgt | rfl
  · exact corollary_1_3_lp_gaussian_minkowski_gt_one hn hgt hc hK (hh_pos hgt) heq
  · refine corollary_1_3_lp_gaussian_minkowski_eq_one hn hc hK fun x ↦ ?_
    simpa [sub_self, Real.rpow_zero] using heq x

end Corollaries

/-! ### Section 4: Active positive witnesses on `S²` -/

section Witnesses

/-- Concrete positive witness on `S²` (`n = 2`) verifying that the hypotheses of
`corollary_1_3_lp_gaussian_minkowski_eq_one` and `corollary_1_3_lp_gaussian_minkowski_gt_one`
are simultaneously satisfied by the unit ball `K = closedBall 0 1` in `ℝ³`. -/
theorem corollary_1_3_unit_ball_witness :
    let K : ConvexBody (Euc 2) := ConvexBody.closedBall (0 : Euc 2) 1 zero_le_one
    K.IsSmoothStrictlyConvex ∧
      (∀ x : Sph 2, 0 < K.innerSupportFun x.1) ∧
      (∀ x : Sph 2,
        Real.exp ((1 / 2 : ℝ) * ‖gradient K.innerSupportFun x.1‖ ^ 2) *
          K.gaussCurvature x = Real.exp (1 / 2 : ℝ)) ∧
      (∀ x : Sph 2,
        (K.innerSupportFun x.1) ^ ((2 : ℝ) - 1) *
          Real.exp ((1 / 2 : ℝ) * ‖gradient K.innerSupportFun x.1‖ ^ 2) *
          K.gaussCurvature x = Real.exp (1 / 2 : ℝ)) := by
  intro K
  have hK : K.IsSmoothStrictlyConvex := IsSmoothStrictlyConvex.closedBall 0 zero_lt_one
  have hsupp (z : Euc 2) : K.innerSupportFun z = ‖z‖ := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
    simp
  have hsupp_sph (x : Sph 2) : K.innerSupportFun x.1 = 1 := by
    rw [hsupp x.1, norm_eq_of_mem_sphere x]
  have hgrad_norm (x : Sph 2) : ‖gradient K.innerSupportFun x.1‖ = 1 := by
    have hgrad_eq : gradient K.innerSupportFun x.1 = x.1 := by
      have hfd : HasFDerivAt K.innerSupportFun (InnerProductSpace.toDual ℝ (Euc 2) x.1) x.1 := by
        have h1 := (Real.hasDerivAt_sqrt
          (by rw [norm_eq_of_mem_sphere x]; norm_num : ‖x.1‖ ^ 2 ≠ 0)).comp_hasFDerivAt
          x.1 (hasStrictFDerivAt_norm_sq x.1).hasFDerivAt
        have hfun : (fun z : Euc 2 ↦ Real.sqrt (‖z‖ ^ 2)) = K.innerSupportFun :=
          funext fun z ↦ by rw [Real.sqrt_sq (norm_nonneg z), hsupp z]
        change HasFDerivAt (fun z : Euc 2 ↦ Real.sqrt (‖z‖ ^ 2)) _ x.1 at h1
        rw [hfun, Real.sqrt_sq (norm_nonneg _), norm_eq_of_mem_sphere x] at h1
        convert h1 using 1
        ext v; simp [nsmul_eq_mul]
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    rw [hgrad_eq, norm_eq_of_mem_sphere x]
  refine ⟨hK, fun x ↦ by rw [hsupp_sph x]; exact zero_lt_one, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hgrad_norm x, gaussCurvature_closedBall_one]; simp
  · rw [hsupp_sph x, hgrad_norm x, gaussCurvature_closedBall_one]; simp

end Witnesses

end NonHomogeneousCurvature
