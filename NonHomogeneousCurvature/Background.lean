import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
import PaperLib.Geometry.Convex.MixedVolume.NewtonTensor
import PaperLib.Geometry.Convex.MixedVolume.SmoothBilinear
import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Background Spherical Calculus, Elementary Symmetric Operators, and Integration by Parts

Foundational definitions and calculus lemmas on the round unit sphere `S^n ⊂ ℝ^{n+1}` for the
formalization of M. N. Ivaki, *Uniqueness of solutions to a class of non-homogeneous curvature
problems* (`arXiv:2307.06252`).

## Main declarations

- **1-homogeneous extension and curvature operators on `S^n`**:
  `NonHomogeneousCurvature.homogExt`, `NonHomogeneousCurvature.euclidGrad`,
  `NonHomogeneousCurvature.supportHessian`, `NonHomogeneousCurvature.elemSymmSupport`,
  `NonHomogeneousCurvature.IsConvexOnSphere`, `NonHomogeneousCurvature.IsStrictlyConvexOnSphere`,
  `NonHomogeneousCurvature.IsEvenOnSphere`, `NonHomogeneousCurvature.IsKConvexOnSphere`.
- **Spherical calculus, bivariate chain rule, and integration by parts**:
  `NonHomogeneousCurvature.norm_euclidGrad_sq_eq`,
  `NonHomogeneousCurvature.elemSymmSupport_one_eq_laplaceBeltrami_add`,
  `NonHomogeneousCurvature.norm_euclidGrad_mul_inner_mgradient_norm_euclidGrad_eq`,
  `NonHomogeneousCurvature.sqrt_norm_euclidGrad_sq_add_mul_inner_mgradient_eq`,
  `NonHomogeneousCurvature.mgradient_comp₂`,
  `NonHomogeneousCurvature.integral_mul_laplaceBeltrami_toSphere`,
  `NonHomogeneousCurvature.integral_euclidGrad_mul_elemSymmSupport_eq_zero_of_isEven`,
  `NonHomogeneousCurvature.neg_mul_integral_sq_elemSymmSupport_succ_eq_of_isConvex`.
- **Ball characterization without sign assumption on `h`**:
  `NonHomogeneousCurvature.eq_const_of_mgradient_eq_zero_sphere`,
  `NonHomogeneousCurvature.eq_closedBall_of_innerSupportFun_eq_const_of_isC2Plus`,
  `NonHomogeneousCurvature.eq_closedBall_of_mgradient_innerSupportFun_eq_zero_of_isC2Plus`.
-/

noncomputable section

namespace NonHomogeneousCurvature

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix Pointwise

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Ambient Euclidean space `ℝ^{n+1}`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- Round unit sphere `S^n ⊂ ℝ^{n+1}`. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : Euc n) 1

/-! ### Basic sphere and ambient helpers -/

lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have h := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h; norm_num at h

lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 :=
  ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

def northPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩

lemma finrank_orth_sphere_succ (n : ℕ) (x : Sph n) :
    Module.finrank ℝ (ℝ ∙ (x : Euc n))ᗮ = n :=
  finrank_orth_span_sphere (Nat.le_add_left 1 n) x

lemma starProjection_orth_span_sphere {n : ℕ} (x : Sph n) (v : Euc n) :
    (ℝ ∙ x.1)ᗮ.starProjection v = v - ⟪x.1, v⟫_ℝ • x.1 := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
      mul_one, sub_self]
  · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x.1)

lemma integrable_of_continuous_toSphere {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Sph n → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma contMDiff_comp_coe_sphere_of_contDiffOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {f : Euc n → F}
    (hf : ContDiffOn ℝ m f ({0}ᶜ : Set (Euc n))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) m (fun x : Sph n ↦ f x.1) := fun x ↦
  (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (sphere_val_ne_zero x))).contMDiffAt.comp x (contMDiff_coe_sphere x)

lemma contDiffOn_gradient_of_contDiffOn {n : ℕ} {m : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) h ({0}ᶜ : Set (Euc n))) :
    ContDiffOn ℝ m (gradient h) ({0}ᶜ : Set (Euc n)) :=
  (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (fun _ hz ↦ ((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      (m := m) le_rfl).contDiffWithinAt)

lemma differentiableAt_gradient_of_contDiffOn {n : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n))) {z : Euc n} (hz : z ≠ 0) :
    DifferentiableAt ℝ (gradient h) z :=
  ((contDiffOn_gradient_of_contDiffOn (m := 1) hh).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt one_ne_zero

lemma continuousOn_fderiv_gradient {n : ℕ} {h : Euc n → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n))) :
    ContinuousOn (fun z : Euc n ↦ fderiv ℝ (gradient h) z) ({0}ᶜ : Set (Euc n)) :=
  (contDiffOn_gradient_of_contDiffOn (m := 1) hh).continuousOn_fderiv_of_isOpen
    isClosed_singleton.isOpen_compl le_rfl

lemma sphereTangentEquiv_mgradient_comp_coe {n : ℕ} {f : Euc n → ℝ} {x : Sph n}
    (hf : DifferentiableAt ℝ f x.1) :
    TauCeti.sphereTangentEquiv (n := n) x
        (TauCeti.Manifold.mgradient (𝓡 n) (f ∘ Subtype.val) x) =
      (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (gradient f x.1) := by
  let g_perp : (ℝ ∙ x.1)ᗮ := (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (gradient f x.1)
  have heq : TauCeti.Manifold.mgradient (𝓡 n) (f ∘ Subtype.val) x =
      (TauCeti.sphereTangentEquiv (n := n) x).symm g_perp := by
    refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
    have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) Subtype.val x :=
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    rw [← (TauCeti.sphereTangentEquiv (n := n) x).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply, Submodule.coe_inner,
      Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ x.1)ᗮ.starProjection_eq_self_iff.mpr
        (TauCeti.sphereTangentEquiv (n := n) x v).property,
      ← TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hι v]
  rw [heq, LinearIsometryEquiv.apply_symm_apply]

/-! ### 1-homogeneous extensions, Euclidean gradient, and `σ_k` on `S^n` -/

/-- Positively 1-homogeneous extension of `u : S^n → ℝ` to `ℝ^{n+1}`. -/
def homogExt {n : ℕ} (u : Sph n → ℝ) (z : Euc n) : ℝ :=
  if hz : z = 0 then 0 else ‖z‖ * u (unitDir hz)

@[simp] lemma homogExt_zero {n : ℕ} (u : Sph n → ℝ) : homogExt u 0 = 0 := by
  simp [homogExt]

@[simp] lemma homogExt_coe {n : ℕ} (u : Sph n → ℝ) (x : Sph n) : homogExt u x.1 = u x := by
  have hx : x.1 ≠ 0 := sphere_val_ne_zero x
  simp only [homogExt, hx, ↓reduceDIte, norm_eq_of_mem_sphere x, one_mul]
  congr 1
  exact Subtype.ext (by simp [unitDir, norm_eq_of_mem_sphere x])

lemma homogExt_comp_coe {n : ℕ} (u : Sph n → ℝ) : homogExt u ∘ Subtype.val = u :=
  funext (homogExt_coe u)

lemma homogExt_smul_of_nonneg {n : ℕ} (u : Sph n → ℝ) (z : Euc n) {c : ℝ} (hc : 0 ≤ c) :
    homogExt u (c • z) = c * homogExt u z := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hz : z = 0
    · simp [hz]
    · have hcz : c • z ≠ 0 := smul_ne_zero hc_pos.ne' hz
      simp only [homogExt, hz, hcz, ↓reduceDIte, norm_smul, Real.norm_of_nonneg hc]
      have hdir : unitDir hcz = unitDir hz := Subtype.ext (by
        change ‖c • z‖⁻¹ • (c • z) = ‖z‖⁻¹ • z
        rw [norm_smul, Real.norm_of_nonneg hc, mul_inv_rev, smul_smul]
        congr 1
        field_simp [hc_pos.ne', (norm_pos_iff.mpr hz).ne'])
      rw [hdir]; ring

lemma homogExt_innerSupportFun {n : ℕ} (K : ConvexBody (Euc n)) :
    homogExt (K.innerSupportFun ∘ Subtype.val) = K.innerSupportFun := by
  funext z
  by_cases hz : z = 0
  · subst hz; simp [innerSupportFun_zero]
  · simp only [homogExt, hz, ↓reduceDIte, Function.comp_apply]
    conv_rhs => rw [← norm_smul_unitDir hz]
    rw [K.innerSupportFun_smul_of_nonneg _ (norm_nonneg z)]

lemma homogExt_eq_homogC2OfSphereMul {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    homogExt u =
      (homogC2OfSphereMul hu
        ⟨(closedUnitBall (Euc n)).innerSupportFun,
          unitBall_innerSupportFun_mem_homogC2Submodule (n + 1)⟩).val := by
  funext z
  by_cases hz : z = 0
  · simp [homogExt, hz]
  · simp only [homogExt, homogC2OfSphereMul_def, hz, ↓reduceDIte,
      innerSupportFun_closedUnitBall]
    rw [mul_comm]
    rfl

lemma homogExt_mem_homogC2Submodule {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    homogExt u ∈ homogC2Submodule (n + 1) := by
  rw [homogExt_eq_homogC2OfSphereMul hu]
  exact (homogC2OfSphereMul hu _).property

lemma contDiffOn_homogExt {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    ContDiffOn ℝ 2 (homogExt u) ({0}ᶜ : Set (Euc n)) :=
  (mem_homogC2Submodule_iff.mp (homogExt_mem_homogC2Submodule hu)).1

/-- Euclidean gradient `Du(x) = ∇(homogExt u)(x)` of the 1-homogeneous extension of `u` at `x ∈ S^n`. -/
def euclidGrad {n : ℕ} (u : Sph n → ℝ) (x : Sph n) : Euc n :=
  gradient (homogExt u) x.1

/-- Spherical modified Hessian operator `A[u](x) = ∇̄²u + u ḡ` acting on `x^⊥`. -/
def supportHessian {n : ℕ} (u : Sph n → ℝ) (x : Sph n) : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ :=
  tangentialHessian (homogExt u) x.1

/-- `k`-th elementary symmetric function `σ_k(∇̄²u + u ḡ, ḡ)` at `x ∈ S^n`. -/
def elemSymmSupport {n : ℕ} (k : ℕ) (u : Sph n → ℝ) (x : Sph n) : ℝ :=
  LinearMap.elemSymm k (supportHessian u x)

/-- A `C²` function `u : S^n → ℝ` is convex if `∇̄²u + u ḡ ≥ 0` everywhere on `S^n`. -/
def IsConvexOnSphere {n : ℕ} (u : Sph n → ℝ) : Prop :=
  ∀ (x : Sph n) (w : (ℝ ∙ x.1)ᗮ), 0 ≤ ⟪w, supportHessian u x w⟫_ℝ

/-- A `C²` function `u : S^n → ℝ` is strictly convex if `∇̄²u + u ḡ > 0` everywhere on `S^n`. -/
def IsStrictlyConvexOnSphere {n : ℕ} (u : Sph n → ℝ) : Prop :=
  ∀ (x : Sph n) (w : (ℝ ∙ x.1)ᗮ), w ≠ 0 → 0 < ⟪w, supportHessian u x w⟫_ℝ

/-- A function `u : S^n → ℝ` is even if `u(-x) = u(x)` for all `x ∈ S^n`. -/
def IsEvenOnSphere {n : ℕ} (u : Sph n → ℝ) : Prop :=
  ∀ x : Sph n, u (-x) = u x

/-- A `C²` function `u : S^n → ℝ` is `k`-convex (`[GMTZ10, Def. 3.1]`) if `σ_j(A[u]) > 0` for
`1 ≤ j ≤ k`. -/
def IsKConvexOnSphere {n : ℕ} (k : ℕ) (u : Sph n → ℝ) : Prop :=
  ∀ (x : Sph n) (j : ℕ), 1 ≤ j → j ≤ k → 0 < elemSymmSupport j u x

lemma euclidGrad_innerSupportFun {n : ℕ} (K : ConvexBody (Euc n)) (x : Sph n) :
    euclidGrad (K.innerSupportFun ∘ Subtype.val) x = gradient K.innerSupportFun x.1 := by
  simp [euclidGrad, homogExt_innerSupportFun]

lemma supportHessian_innerSupportFun {n : ℕ} (K : ConvexBody (Euc n)) (x : Sph n) :
    supportHessian (K.innerSupportFun ∘ Subtype.val) x = tangentialHessian K.innerSupportFun x.1 := by
  simp [supportHessian, homogExt_innerSupportFun]

lemma elemSymmSupport_zero {n : ℕ} (u : Sph n → ℝ) (x : Sph n) :
    elemSymmSupport 0 u x = 1 :=
  LinearMap.elemSymm_zero _

lemma elemSymmSupport_one {n : ℕ} (u : Sph n → ℝ) (x : Sph n) :
    elemSymmSupport 1 u x = LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ (supportHessian u x) :=
  LinearMap.elemSymm_one _

lemma elemSymmSupport_of_gt {n k : ℕ} (hk : n < k) (u : Sph n → ℝ) (x : Sph n) :
    elemSymmSupport k u x = 0 :=
  LinearMap.elemSymm_of_gt (by rwa [finrank_orth_sphere_succ]) _

lemma supportHessian_isSymmetric {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (x : Sph n) : (supportHessian u x).IsSymmetric :=
  tangentialHessian_isSymmetric (contDiffOn_homogExt hu) (sphere_val_ne_zero x)

lemma euclidGrad_eq_add_mgradient {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (x : Sph n) :
    euclidGrad u x = u x • x.1 +
      (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x) : Euc n) := by
  have h2 := contDiffOn_homogExt hu
  have hdiff : DifferentiableAt ℝ (homogExt u) x.1 :=
    (h2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (sphere_val_ne_zero x))).differentiableAt (by norm_num)
  have hin : ⟪x.1, gradient (homogExt u) x.1⟫_ℝ = u x := by
    rw [real_inner_comm, inner_gradient_self_eq h2 (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc)
      (sphere_val_ne_zero x), homogExt_coe]
  have hmg : TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x) =
      (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (gradient (homogExt u) x.1) := by
    simpa [homogExt_comp_coe] using sphereTangentEquiv_mgradient_comp_coe hdiff
  rw [hmg, Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere, hin,
    add_sub_cancel]
  rfl

lemma norm_euclidGrad_sq_eq {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (x : Sph n) :
    ‖euclidGrad u x‖ ^ 2 = u x ^ 2 + ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 := by
  let w := TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)
  have horth : ⟪u x • x.1, (w : Euc n)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
  rw [euclidGrad_eq_add_mgradient hu x, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
    norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs, sq_abs, Submodule.norm_coe,
    LinearIsometryEquiv.norm_map]

lemma norm_euclidGrad_pos_of_pos {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    {x : Sph n} (hx : 0 < u x) : 0 < ‖euclidGrad u x‖ := by
  have hsq : 0 < ‖euclidGrad u x‖ ^ 2 := by
    rw [norm_euclidGrad_sq_eq hu x]
    positivity
  exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at hsq; norm_num at hsq)

lemma hessian_add_mul_inner_eq {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (x : Sph n) (v₁ v₂ : TangentSpace (𝓡 n) x) :
    TauCeti.Manifold.hessian (𝓡 n) u x v₁ v₂ + u x * ⟪v₁, v₂⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv (n := n) x v₁,
        supportHessian u x (TauCeti.sphereTangentEquiv (n := n) x v₂)⟫_ℝ := by
  have h2 := contDiffOn_homogExt hu
  have hcont2 : ContDiffAt ℝ 2 (homogExt u) x.1 :=
    h2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (sphere_val_ne_zero x))
  have heuler : ⟪gradient (homogExt u) x.1, x.1⟫_ℝ = u x := by
    rw [inner_gradient_self_eq h2 (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc)
      (sphere_val_ne_zero x), homogExt_coe]
  let e := (InnerProductSpace.toDual ℝ (Euc n)).toContinuousLinearEquiv
  have hgrad_fd : fderiv ℝ (gradient (homogExt u)) x.1 =
      e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (homogExt u)) x.1) :=
    (e.symm.toContinuousLinearMap.hasFDerivAt.comp x.1
      ((hcont2.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hfd2 (a b : Euc n) : fderiv ℝ (fderiv ℝ (homogExt u)) x.1 a b =
      ⟪fderiv ℝ (gradient (homogExt u)) x.1 a, b⟫_ℝ := by
    rw [hgrad_fd, ContinuousLinearMap.comp_apply]
    exact (congrArg (fun φ : StrongDual ℝ (Euc n) ↦ φ b) (e.apply_symm_apply _)).symm
  let u₁ := TauCeti.sphereTangentEquiv (n := n) x v₁
  let u₂ := TauCeti.sphereTangentEquiv (n := n) x v₂
  have hrhs : ⟪u₁, supportHessian u x u₂⟫_ℝ =
      ⟪fderiv ℝ (gradient (homogExt u)) x.1 u₁.1, u₂.1⟫_ℝ := by
    dsimp only [supportHessian]
    rw [real_inner_comm, inner_tangentialHessian_eq,
      inner_fderiv_gradient_symm h2 (sphere_val_ne_zero x), real_inner_comm]
  have hcomp := TauCeti.hessian_comp_coe_sphere hcont2 v₁ v₂
  rw [homogExt_comp_coe] at hcomp
  rw [hcomp, heuler, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, hfd2, TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
    TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv, hrhs]
  ring

lemma elemSymmSupport_one_eq_laplaceBeltrami_add {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (x : Sph n) :
    elemSymmSupport 1 u x = TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x + (n : ℝ) * u x := by
  have hdim_T : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    (TauCeti.sphereTangentEquiv (n := n) x).toLinearEquiv.finrank_eq.trans
      (finrank_orth_sphere_succ n x)
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr hdim_T)
  let b' : OrthonormalBasis (Fin n) ℝ (ℝ ∙ x.1)ᗮ := b.map (TauCeti.sphereTangentEquiv (n := n) x)
  rw [elemSymmSupport_one, LinearMap.trace_eq_sum_inner (supportHessian u x) b',
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) u x b]
  have hsum : ∑ i : Fin n, ⟪b' i, supportHessian u x (b' i)⟫_ℝ =
      ∑ i : Fin n, (TauCeti.Manifold.hessian (𝓡 n) u x (b i) (b i) + u x) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simpa [b', real_inner_self_eq_norm_sq, b.orthonormal.1 i] using
        (hessian_add_mul_inner_eq hu x (b i) (b i)).symm
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma continuous_euclidGrad {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    Continuous (euclidGrad u) :=
  (contDiffOn_gradient_of_contDiffOn (m := 1) (contDiffOn_homogExt hu)).continuousOn.comp_continuous
    continuous_subtypeVal sphere_val_ne_zero

lemma continuous_coe_mgradient {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    Continuous (fun x : Sph n ↦
      (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x) : Euc n)) := by
  refine ((continuous_euclidGrad hu).sub
    (hu.continuous.smul continuous_subtypeVal)).congr fun x ↦ ?_
  have hdecomp := euclidGrad_eq_add_mgradient hu x
  exact (eq_sub_of_add_eq' hdecomp.symm).symm

lemma continuous_elemSymmSupport {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (k : ℕ) : Continuous (elemSymmSupport k u) := by
  by_cases hk : k ≤ n
  · have hF : homogExt u ∈ homogC2Submodule (n + 1) := homogExt_mem_homogC2Submodule hu
    let F : homogC2Submodule (n + 1) := ⟨homogExt u, hF⟩
    let B : homogC2Submodule (n + 1) :=
      ⟨(closedUnitBall (Euc n)).innerSupportFun,
        unitBall_innerSupportFun_mem_homogC2Submodule (n + 1)⟩
    let tup : Fin n → homogC2Submodule (n + 1) := fun i ↦ if i.val < k then F else B
    have hcont_md := continuous_mixedDiscriminant_tangentialHessian (F := fun i ↦ (tup i).val)
      (Nat.le_add_left 1 n)
      (fun i ↦ (mem_homogC2Submodule_iff.mp (tup i).property).1)
      (fun i x c hc ↦ (mem_homogC2Submodule_iff.mp (tup i).property).2 x c hc)
    refine ((continuous_const (y := (n.choose k : ℝ))).mul hcont_md).congr fun x ↦ ?_
    have hdim : Module.finrank ℝ (ℝ ∙ x.1)ᗮ = n := finrank_orth_sphere_succ n x
    dsimp only [elemSymmSupport, supportHessian, Pi.mul_apply]
    rw [LinearMap.elemSymm_of_le (hk.trans_eq hdim.symm),
      show ((Module.finrank ℝ (ℝ ∙ x.1)ᗮ).choose k : ℝ) = (n.choose k : ℝ) by rw [hdim]]
    congr 1
    refine congrArg LinearMap.mixedDiscriminant (funext fun j ↦ ?_)
    have hj : j.val < n := j.isLt.trans_eq hdim
    change tangentialHessian (tup ⟨j.val, hj⟩).val x.1 = _
    dsimp only [tup]
    split_ifs with hjk
    · rfl
    · exact tangentialHessian_closedUnitBall x
  · rw [show elemSymmSupport k u = fun _ ↦ 0 from
      funext fun x ↦ elemSymmSupport_of_gt (Nat.lt_of_not_ge hk) u x]
    exact continuous_const

/-! ### Spectral nonnegativity for convex `u` -/

lemma elemSymmSupport_nonneg_of_isConvexOnSphere {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u) (k : ℕ) (x : Sph n) :
    0 ≤ elemSymmSupport k u x := by
  have hsym := supportHessian_isSymmetric hu x
  have hdim : Module.finrank ℝ (ℝ ∙ x.1)ᗮ = n := finrank_orth_sphere_succ n x
  let b := hsym.eigenvectorBasis hdim
  let lam := hsym.eigenvalues hdim
  have hlam_nn (i : Fin n) : 0 ≤ lam i := by
    have h := hconv x (b i)
    rw [hsym.apply_eigenvectorBasis hdim i, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h
    exact h
  dsimp only [elemSymmSupport]
  rw [LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis b
    (fun i ↦ hsym.apply_eigenvectorBasis hdim i) k]
  exact Finset.sum_nonneg fun I _ ↦ Finset.prod_nonneg fun i _ ↦ hlam_nn i

lemma comp_newtonTensor_nonneg_of_isConvexOnSphere {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u) (k : ℕ) (x : Sph n)
    (w : (ℝ ∙ x.1)ᗮ) :
    0 ≤ ⟪w, (supportHessian u x ∘ₗ LinearMap.newtonTensor k (supportHessian u x)) w⟫_ℝ := by
  cases k with
  | zero => simp
  | succ k' =>
    have hsym := supportHessian_isSymmetric hu x
    have hdim : Module.finrank ℝ (ℝ ∙ x.1)ᗮ = n := finrank_orth_sphere_succ n x
    let b := hsym.eigenvectorBasis hdim
    let lam := hsym.eigenvalues hdim
    have hlam_nn (i : Fin n) : 0 ≤ lam i := by
      have h := hconv x (b i)
      rw [hsym.apply_eigenvectorBasis hdim i, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one] at h
      exact h
    let T := supportHessian u x
    let M : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ := T ∘ₗ LinearMap.newtonTensor (k' + 1) T
    have hMb (i : Fin n) :
        M (b i) = (lam i * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) • b i := by
      dsimp only [M, LinearMap.comp_apply]
      rw [LinearMap.newtonTensor_apply_of_orthonormalBasis b
          (fun j ↦ hsym.apply_eigenvectorBasis hdim j) (Nat.succ_pos k') i,
        Nat.succ_sub_one, map_smul, hsym.apply_eigenvectorBasis hdim i, smul_smul, mul_comm]
      rfl
    have hMw : M w = ∑ i : Fin n,
        (⟪b i, w⟫_ℝ * (lam i * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j)) • b i := by
      conv_lhs => rw [← b.sum_repr' w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hMb i, smul_smul]
    rw [hMw, inner_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm w (b i)]
    have hsq : 0 ≤ ⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ := mul_self_nonneg _
    have hcoeff : 0 ≤ lam i * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j :=
      mul_nonneg (hlam_nn i) (Finset.sum_nonneg fun I _ ↦ Finset.prod_nonneg fun j _ ↦ hlam_nn j)
    rw [show ⟪w, b i⟫_ℝ * (lam i * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) *
        ⟪w, b i⟫_ℝ =
        (lam i * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) *
          (⟪w, b i⟫_ℝ * ⟪w, b i⟫_ℝ) by ring]
    exact mul_nonneg hcoeff hsq

/-! ### Gradient of `‖Du‖` and `√(‖Du‖² + ε²)` on `S^n` -/

lemma contMDiff_norm_euclidGrad_sq {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ ‖euclidGrad u x‖ ^ 2) :=
  (contDiff_norm_sq ℝ).contMDiff.comp
    (contMDiff_comp_coe_sphere_of_contDiffOn
      (contDiffOn_gradient_of_contDiffOn (m := 1) (contDiffOn_homogExt hu)))

lemma contMDiff_norm_euclidGrad {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (hpos : ∀ x : Sph n, 0 < ‖euclidGrad u x‖) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ ‖euclidGrad u x‖) := by
  rw [show (fun x : Sph n ↦ ‖euclidGrad u x‖) =
      fun x ↦ Real.sqrt (‖euclidGrad u x‖ ^ 2) from
    funext fun _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
  exact fun x ↦ (Real.contDiffAt_sqrt (pow_pos (hpos x) 2).ne').contMDiffAt.comp x
    (contMDiff_norm_euclidGrad_sq hu x)

lemma contMDiff_sqrt_norm_euclidGrad_sq_add_sq {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) {ε : ℝ} (hε : 0 < ε) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ Real.sqrt (‖euclidGrad u x‖ ^ 2 + ε ^ 2)) := fun x ↦
  (Real.contDiffAt_sqrt (by positivity : ‖euclidGrad u x‖ ^ 2 + ε ^ 2 ≠ 0)).contMDiffAt.comp x
    ((contMDiff_norm_euclidGrad_sq hu x).add contMDiffAt_const)

lemma inner_mgradient_half_norm_euclidGrad_sq_eq {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (x : Sph n) :
    ⟪TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ (1 / 2 : ℝ) * ‖euclidGrad u y‖ ^ 2) x,
        TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
        supportHessian u x
          (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ := by
  have h2 := contDiffOn_homogExt hu
  have hx_ne := sphere_val_ne_zero x
  let g := gradient (homogExt u)
  have hg_diff := differentiableAt_gradient_of_contDiffOn h2 hx_ne
  let Q : Euc n → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖g z‖ ^ 2
  have hQ_grad : HasGradientAt Q (fderiv ℝ g x.1 (g x.1)) x.1 := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have hbil := ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).hasFDerivAt
      (g x.1, g x.1)).comp x.1 (hg_diff.hasFDerivAt.prodMk hg_diff.hasFDerivAt)
    rw [show Q = fun z ↦ (1 / 2 : ℝ) * ⟪g z, g z⟫_ℝ from
      funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]]
    refine (hbil.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    have hb_apply : (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc n)).deriv (g x.1, g x.1))
        (fderiv ℝ g x.1 w, fderiv ℝ g x.1 w)) =
        ⟪g x.1, fderiv ℝ g x.1 w⟫_ℝ + ⟪fderiv ℝ g x.1 w, g x.1⟫_ℝ := rfl
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hb_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hs1 := (inner_fderiv_gradient_symm h2 hx_ne (g x.1) w).symm
    have hs2 := (inner_fderiv_gradient_symm h2 hx_ne w (g x.1)).trans (real_inner_comm _ w)
    change _ * (⟪g x.1, fderiv ℝ g x.1 w⟫_ℝ + ⟪fderiv ℝ g x.1 w, g x.1⟫_ℝ) = _
    rw [hs1, hs2]; ring
  let w₀ : (ℝ ∙ x.1)ᗮ :=
    TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)
  have hH_grad : fderiv ℝ g x.1 (g x.1) = fderiv ℝ g x.1 w₀.1 := by
    dsimp only [g]
    have hg_eq : gradient (homogExt u) x.1 = u x • x.1 + (w₀ : Euc n) :=
      euclidGrad_eq_add_mgradient hu x
    rw [hg_eq, map_add, map_smul,
      fderiv_gradient_self h2 (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc) hx_ne,
      smul_zero, zero_add]
  have hQ_comp : (Q ∘ Subtype.val) = fun y : Sph n ↦ (1 / 2 : ℝ) * ‖euclidGrad u y‖ ^ 2 := rfl
  rw [← hQ_comp, ← (TauCeti.sphereTangentEquiv (n := n) x).inner_map_map,
    sphereTangentEquiv_mgradient_comp_coe hQ_grad.differentiableAt, hQ_grad.gradient, hH_grad]
  change ⟪(ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (fderiv ℝ g x.1 w₀.1), w₀⟫_ℝ =
    ⟪w₀, tangentialHessian (homogExt u) x.1 w₀⟫_ℝ
  rw [← tangentialHessian_apply, real_inner_comm]

lemma norm_euclidGrad_mul_inner_mgradient_norm_euclidGrad_eq {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hpos : ∀ y : Sph n, 0 < ‖euclidGrad u y‖) (x : Sph n) :
    ‖euclidGrad u x‖ *
        ⟪TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ ‖euclidGrad u y‖) x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
        supportHessian u x
          (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ := by
  let ψ : Sph n → ℝ := fun y ↦ ‖euclidGrad u y‖
  let sqHalf : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  have hder : HasDerivAt sqHalf (ψ x) (ψ x) := by
    convert (hasDerivAt_pow 2 (ψ x)).const_mul (1 / 2 : ℝ) using 1; ring
  have hchain : TauCeti.Manifold.mgradient (𝓡 n) (sqHalf ∘ ψ) x =
      ψ x • TauCeti.Manifold.mgradient (𝓡 n) ψ x :=
    TauCeti.Manifold.mgradient_comp_hasDerivAt hder
      ((contMDiff_norm_euclidGrad hu hpos x).mdifferentiableAt one_ne_zero)
  have hcomp : sqHalf ∘ ψ = fun y : Sph n ↦ (1 / 2 : ℝ) * ‖euclidGrad u y‖ ^ 2 := rfl
  rw [hcomp] at hchain
  rw [← real_inner_smul_left, ← hchain]
  exact inner_mgradient_half_norm_euclidGrad_sq_eq hu x

lemma sqrt_norm_euclidGrad_sq_add_mul_inner_mgradient_eq {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) {ε : ℝ} (hε : 0 < ε) (x : Sph n) :
    Real.sqrt (‖euclidGrad u x‖ ^ 2 + ε ^ 2) *
        ⟪TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦ Real.sqrt (‖euclidGrad u y‖ ^ 2 + ε ^ 2)) x,
          TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ =
      ⟪TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x),
        supportHessian u x
          (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))⟫_ℝ := by
  let r : Sph n → ℝ := fun y ↦ Real.sqrt (‖euclidGrad u y‖ ^ 2 + ε ^ 2)
  let qf : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t ^ 2 - ε ^ 2)
  have hder : HasDerivAt qf (r x) (r x) := by
    convert ((hasDerivAt_pow 2 (r x)).sub_const (ε ^ 2)).const_mul (1 / 2 : ℝ) using 1; ring
  have hchain : TauCeti.Manifold.mgradient (𝓡 n) (qf ∘ r) x =
      r x • TauCeti.Manifold.mgradient (𝓡 n) r x :=
    TauCeti.Manifold.mgradient_comp_hasDerivAt hder
      ((contMDiff_sqrt_norm_euclidGrad_sq_add_sq hu hε x).mdifferentiableAt one_ne_zero)
  have heq : qf ∘ r = fun y : Sph n ↦ (1 / 2 : ℝ) * ‖euclidGrad u y‖ ^ 2 := by
    funext y
    simp only [Function.comp_apply, qf, r, Real.sq_sqrt (by positivity : 0 ≤ ‖euclidGrad u y‖ ^ 2 + ε ^ 2),
      add_sub_cancel_right]
  rw [heq] at hchain
  rw [← real_inner_smul_left, ← hchain]
  exact inner_mgradient_half_norm_euclidGrad_sq_eq hu x

/-! ### Bivariate chain rule on `(0, ∞)²` -/

lemma hasDerivAt_comp₂_fst {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ φ t y) (fderiv ℝ (Function.uncurry φ) (x, y) (1, 0)) x := by
  have hmem : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hx, hy⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (x, y) :=
    (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt one_ne_zero
  have hι : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x := by
    simpa using ((ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt (x := x)).add_const (0, y)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x hι

lemma hasDerivAt_comp₂_snd {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t ↦ φ x t) (fderiv ℝ (Function.uncurry φ) (x, y) (0, 1)) y := by
  have hmem : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hx, hy⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (x, y) :=
    (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt one_ne_zero
  have hι : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y := by
    simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt (x := y)).const_add (x, 0)
  exact hdiff.hasFDerivAt.comp_hasDerivAt y hι

lemma deriv_log_comp₂_fst {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun t ↦ Real.log (φ t y)) x = (φ x y)⁻¹ * deriv (fun t ↦ φ t y) x := by
  have hd₁ := hasDerivAt_comp₂_fst hφ hx hy
  rw [hd₁.deriv]
  exact ((Real.hasDerivAt_log (hφ_pos x y hx hy).ne').comp x hd₁).deriv

lemma contMDiff_comp₂ {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g)
    (hf_pos : ∀ y : Sph n, 0 < f y) (hg_pos : ∀ y : Sph n, 0 < g y) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun y : Sph n ↦ φ (f y) (g y)) := fun y ↦ by
  have hmem : (f y, g y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hf_pos y, hg_pos y⟩
  exact (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).contMDiffAt.comp y
    ((hf y).prodMk_space (hg y))

lemma continuous_deriv_comp₂_fst {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ y : Sph n, 0 < f y) (hg_pos : ∀ y : Sph n, 0 < g y) :
    Continuous (fun y : Sph n ↦ deriv (fun t ↦ φ t (g y)) (f y)) := by
  have hfd_cont : Continuous (fun y : Sph n ↦ fderiv ℝ (Function.uncurry φ) (f y, g y)) :=
    (hφ.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp_continuous
      (hf.prodMk hg) (fun y ↦ ⟨hf_pos y, hg_pos y⟩)
  exact (hfd_cont.clm_apply continuous_const).congr fun y ↦
    (hasDerivAt_comp₂_fst hφ (hf_pos y) (hg_pos y)).deriv.symm

lemma continuous_deriv_comp₂_snd {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ y : Sph n, 0 < f y) (hg_pos : ∀ y : Sph n, 0 < g y) :
    Continuous (fun y : Sph n ↦ deriv (fun t ↦ φ (f y) t) (g y)) := by
  have hfd_cont : Continuous (fun y : Sph n ↦ fderiv ℝ (Function.uncurry φ) (f y, g y)) :=
    (hφ.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp_continuous
      (hf.prodMk hg) (fun y ↦ ⟨hf_pos y, hg_pos y⟩)
  exact (hfd_cont.clm_apply continuous_const).congr fun y ↦
    (hasDerivAt_comp₂_snd hφ (hf_pos y) (hg_pos y)).deriv.symm

lemma mgradient_comp₂ {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0)) {f g : Sph n → ℝ} {x : Sph n}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g x)
    (hfx : 0 < f x) (hgx : 0 < g x) :
    mgradient (𝓡 n) (fun y : Sph n ↦ φ (f y) (g y)) x =
      deriv (fun t ↦ φ t (g x)) (f x) • mgradient (𝓡 n) f x +
        deriv (fun t ↦ φ (f x) t) (g x) • mgradient (𝓡 n) g x := by
  have hmem : (f x, g x) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hfx, hgx⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (f x, g x) :=
    (hφ.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)).differentiableAt one_ne_zero
  have hd₁ := (hasDerivAt_comp₂_fst hφ hfx hgx).deriv
  have hd₂ := (hasDerivAt_comp₂_snd hφ hfx hgx).deriv
  have hpair : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ × ℝ) (fun y : Sph n ↦ (f y, g y)) x
      ((mfderiv (𝓡 n) 𝓘(ℝ) f x).prod (mfderiv (𝓡 n) 𝓘(ℝ) g x)) :=
    hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
  have hpair_mv : mvfderiv (𝓡 n) (fun y : Sph n ↦ (f y, g y)) x =
      (mvfderiv (𝓡 n) f x).prod (mvfderiv (𝓡 n) g x) :=
    ContinuousLinearMap.ext fun w ↦ by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hpair.mfderiv,
        NormedSpace.fromTangentSpace_apply]
      ext
      · change (mfderiv (𝓡 n) 𝓘(ℝ) f x w) = mvfderiv (𝓡 n) f x w
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      · change (mfderiv (𝓡 n) 𝓘(ℝ) g x w) = mvfderiv (𝓡 n) g x w
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  have hcomp_eq : (fun y : Sph n ↦ φ (f y) (g y)) =
      (Function.uncurry φ) ∘ (fun y : Sph n ↦ (f y, g y)) := rfl
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_mgradient, inner_mgradient,
    hcomp_eq, TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun y : Sph n ↦ (f y, g y))
      (φ := Function.uncurry φ) hdiff hpair.mdifferentiableAt,
    hpair_mv, ContinuousLinearMap.prod_apply, hd₁, hd₂]
  set L := fderiv ℝ (Function.uncurry φ) (f x, g x)
  set a := mvfderiv (𝓡 n) f x v
  set b := mvfderiv (𝓡 n) g x v
  have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Spherical integration by parts and constancy -/

lemma toSphere_volume_eq_smul_riemannianVolume (n : ℕ) :
    (volume : Measure (Euc n)).toSphere =
      ENNReal.ofReal ((volume : Measure (Euc n)).toSphere.real univ /
        TauCeti.riemannianTotalVolume (𝓡 n) (Sph n)) •
        TauCeti.riemannianVolume (𝓡 n) (Sph n) := by
  have hσ0 : (volume : Measure (Euc n)).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσtop : (volume : Measure (Euc n)).toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hVpos : 0 < TauCeti.riemannianTotalVolume (𝓡 n) (Sph n) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := n)
  have hto : (volume : Measure (Euc n)).toSphere = ((volume : Measure (Euc n)).toSphere univ) •
      TauCeti.Probability.uniformSphereMeasure (Euc n) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, ENNReal.mul_inv_cancel hσ0 hσtop,
      one_smul]
  rw [PaperLib.Geometry.Riemannian.riemannianVolume_sphere_eq_smul_uniformSphereMeasure,
    smul_smul, ← ENNReal.ofReal_mul (div_nonneg measureReal_nonneg hVpos.le),
    div_mul_cancel₀ _ hVpos.ne', Measure.real, ENNReal.ofReal_toReal hσtop, ← hto]

lemma integral_toSphere_eq_smul_integral_riemannianVolume {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Sph n → F) :
    ∫ x, f x ∂(volume : Measure (Euc n)).toSphere =
      ((volume : Measure (Euc n)).toSphere.real univ /
          TauCeti.riemannianTotalVolume (𝓡 n) (Sph n)) •
        ∫ x, f x ∂TauCeti.riemannianVolume (𝓡 n) (Sph n) := by
  have hVpos : 0 < TauCeti.riemannianTotalVolume (𝓡 n) (Sph n) :=
    PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos (d := n)
  conv_lhs => rw [toSphere_volume_eq_smul_riemannianVolume]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hVpos.le)]

theorem integral_mul_laplaceBeltrami_toSphere {n : ℕ} {f g : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g) :
    ∫ x, f x * TauCeti.Manifold.laplaceBeltrami (𝓡 n) g x
        ∂(volume : Measure (Euc n)).toSphere =
      -∫ x, ⟪TauCeti.Manifold.mgradient (𝓡 n) f x, TauCeti.Manifold.mgradient (𝓡 n) g x⟫_ℝ
        ∂(volume : Measure (Euc n)).toSphere := by
  rw [integral_toSphere_eq_smul_integral_riemannianVolume,
    integral_toSphere_eq_smul_integral_riemannianVolume,
    TauCeti.Manifold.integral_mul_laplaceBeltrami hf (HasCompactSupport.of_compactSpace f) hg,
    smul_neg]

theorem eq_const_of_mgradient_eq_zero_sphere {n : ℕ} (hn : 1 ≤ n) {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    (hgrad : ∀ x, TauCeti.Manifold.mgradient (𝓡 n) f x = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  have hrank : 1 < Module.rank ℝ (Euc n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  have : PreconnectedSpace (Sph n) :=
    Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  refine ⟨f (northPole n), fun x ↦ (hf.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (TauCeti.Manifold.mgradient_eq_zero_iff.mp (hgrad z)))
    x (northPole n)⟩

lemma continuous_laplaceBeltrami {n : ℕ} {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) :
    Continuous (TauCeti.Manifold.laplaceBeltrami (𝓡 n) f) := by
  have h1 := continuous_elemSymmSupport hf 1
  have heq : TauCeti.Manifold.laplaceBeltrami (𝓡 n) f =
      fun x ↦ elemSymmSupport 1 f x - (n : ℝ) * f x := funext fun x ↦ by
    rw [elemSymmSupport_one_eq_laplaceBeltrami_add hf x]; ring
  rw [heq]
  exact h1.sub (continuous_const.mul hf.continuous)

/-! ### Evenness and zero centroid for `u σ_k Du` -/

lemma homogExt_neg_of_isEven {n : ℕ} {u : Sph n → ℝ} (heven : IsEvenOnSphere u) (z : Euc n) :
    homogExt u (-z) = homogExt u z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [homogExt, hz, hnz, ↓reduceDIte, norm_neg]
    have hdir : unitDir hnz = -(unitDir hz) := Subtype.ext (by
      change ‖-z‖⁻¹ • (-z) = -(‖z‖⁻¹ • z)
      rw [norm_neg, smul_neg])
    rw [hdir, heven]

lemma gradient_homogExt_neg_of_isEven {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (heven : IsEvenOnSphere u) {z : Euc n} (hz : z ≠ 0) :
    gradient (homogExt u) (-z) = -gradient (homogExt u) z := by
  have h2 := contDiffOn_homogExt hu
  have hd_pos : DifferentiableAt ℝ (homogExt u) z :=
    (h2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt (by norm_num)
  have hd_neg : DifferentiableAt ℝ (homogExt u) (-z) :=
    (h2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (neg_ne_zero.mpr hz))).differentiableAt (by norm_num)
  have hneg_clm : HasFDerivAt (Neg.neg : Euc n → Euc n) (-ContinuousLinearMap.id ℝ (Euc n)) z :=
    (-ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt
  have hcomp := hd_neg.hasGradientAt.hasFDerivAt.comp z hneg_clm
  have heven_fn : (homogExt u ∘ Neg.neg) = homogExt u := funext (homogExt_neg_of_isEven heven)
  rw [heven_fn] at hcomp
  have hfd_eq := hcomp.unique hd_pos.hasGradientAt.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := congrArg (fun L : Euc n →L[ℝ] ℝ ↦ L v) hfd_eq
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, inner_neg_right, inner_neg_left] at hv ⊢
  linarith

lemma euclidGrad_neg_of_isEven {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (heven : IsEvenOnSphere u) (x : Sph n) :
    euclidGrad u (-x) = -euclidGrad u x :=
  gradient_homogExt_neg_of_isEven hu heven (sphere_val_ne_zero x)

lemma fderiv_gradient_homogExt_neg_of_isEven {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (heven : IsEvenOnSphere u) {z : Euc n} (hz : z ≠ 0) :
    fderiv ℝ (gradient (homogExt u)) (-z) = fderiv ℝ (gradient (homogExt u)) z := by
  have h2 := contDiffOn_homogExt hu
  have hd_pos := differentiableAt_gradient_of_contDiffOn h2 hz
  have hd_neg := differentiableAt_gradient_of_contDiffOn h2 (neg_ne_zero.mpr hz)
  have hneg_clm : HasFDerivAt (Neg.neg : Euc n → Euc n) (-ContinuousLinearMap.id ℝ (Euc n)) z :=
    (-ContinuousLinearMap.id ℝ (Euc n)).hasFDerivAt
  have hcomp := hd_neg.hasFDerivAt.comp z hneg_clm
  have hev : (gradient (homogExt u) ∘ Neg.neg) =ᶠ[𝓝 z] (-gradient (homogExt u)) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
    exact gradient_homogExt_neg_of_isEven hu heven hw
  have hneg := (hd_pos.hasFDerivAt.neg).congr_of_eventuallyEq hev
  have hfd_eq := hcomp.unique hneg
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := congrArg (fun L : Euc n →L[ℝ] Euc n ↦ L (-v)) hfd_eq
  simpa using hv

lemma elemSymmSupport_neg_of_isEven {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (heven : IsEvenOnSphere u) (k : ℕ) (x : Sph n) :
    elemSymmSupport k u (-x) = elemSymmSupport k u x := by
  let W₁ := (ℝ ∙ (-x : Sph n).1)ᗮ
  let W₂ := (ℝ ∙ x.1)ᗮ
  have hmem (v : Euc n) : v ∈ W₁ ↔ v ∈ W₂ := by
    change v ∈ (ℝ ∙ (-x.1))ᗮ ↔ v ∈ (ℝ ∙ x.1)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_left, neg_eq_zero]
  let e : W₁ ≃ₗ[ℝ] W₂ :=
    { toFun := fun v ↦ ⟨v.1, (hmem v.1).mp v.2⟩
      invFun := fun v ↦ ⟨v.1, (hmem v.1).mpr v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconj : e.conj (supportHessian u (-x)) = supportHessian u x := by
    refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    let w' : W₁ := ⟨w.1, (hmem w.1).mpr w.2⟩
    change ⟪(supportHessian u (-x) (e.symm v)).1, w'.1⟫_ℝ = ⟪supportHessian u x v, w⟫_ℝ
    dsimp only [supportHessian]
    rw [← Submodule.coe_inner, inner_tangentialHessian_eq, inner_tangentialHessian_eq]
    change ⟪fderiv ℝ (gradient (homogExt u)) (-x.1) v.1, w.1⟫_ℝ =
      ⟪fderiv ℝ (gradient (homogExt u)) x.1 v.1, w.1⟫_ℝ
    rw [fderiv_gradient_homogExt_neg_of_isEven hu heven (sphere_val_ne_zero x)]
  dsimp only [elemSymmSupport]
  rw [← hconj, LinearMap.elemSymm_conj]

/-- For any even `C²` function `u : S^n → ℝ` and any `k : ℕ`, `∫_{S^n} (u σ_k) Du dμ = 0`. -/
theorem integral_euclidGrad_mul_elemSymmSupport_eq_zero_of_isEven {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (heven : IsEvenOnSphere u) (k : ℕ) :
    ∫ x : Sph n, (u x * elemSymmSupport k u x) • euclidGrad u x
        ∂(volume : Measure (Euc n)).toSphere = 0 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let f : Sph n → Euc n := fun x ↦ (u x * elemSymmSupport k u x) • euclidGrad u x
  have hf_cont : Continuous f :=
    (hu.continuous.mul (continuous_elemSymmSupport hu k)).smul (continuous_euclidGrad hu)
  let L : Euc n ≃ₗᵢ[ℝ] Euc n := LinearIsometryEquiv.neg ℝ
  let g : Sph n → Sph n := fun x ↦ -x
  have hg_meas : Measurable g :=
    (continuous_neg.comp continuous_subtypeVal).measurable.subtype_mk
  have hmap : Measure.map g σ = σ := by
    have hm := L.map_toSphere (μ := (volume : Measure (Euc n)))
    rwa [L.measurePreserving.map_eq] at hm
  have hodd (x : Sph n) : f (-x) = -f x := by
    dsimp only [f]
    rw [heven x, elemSymmSupport_neg_of_isEven hu heven k x, euclidGrad_neg_of_isEven hu heven x,
      smul_neg]
  have heq_neg : ∫ x : Sph n, f x ∂σ = -(∫ x : Sph n, f x ∂σ) := by
    calc ∫ x : Sph n, f x ∂σ
        = ∫ x : Sph n, f x ∂(Measure.map g σ) := by rw [hmap]
      _ = ∫ x : Sph n, f (g x) ∂σ :=
          integral_map hg_meas.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ x : Sph n, -f x ∂σ := integral_congr_ae (.of_forall hodd)
      _ = -(∫ x : Sph n, f x ∂σ) := integral_neg f
  have htwo : (2 : ℝ) • ∫ x : Sph n, f x ∂σ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr heq_neg
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-! ### Convex body recovery and squared-support Newton-tensor identity for convex `u` -/

/-- A positive `C²` convex function `u : S^n → ℝ` is the support function of a convex body `K`. -/
def convexBodyOfConvexOnSphere {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    (hconv : IsConvexOnSphere u) (hpos : ∀ x : Sph n, 0 < u x) : ConvexBody (Euc n) :=
  ConvexBody.ofInnerSupportFun (homogExt u)
    (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc)
    (subadd_of_tangentialHessian_nonneg_of_width_nonneg (contDiffOn_homogExt hu)
      (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc)
      (fun x w ↦ by
        rw [← inner_tangentialHessian_eq, real_inner_comm]
        exact hconv x w)
      (fun x ↦ by
        have h1 : 0 ≤ homogExt u x.1 := by rw [homogExt_coe]; exact (hpos x).le
        have h2 : 0 ≤ homogExt u (-x.1) := by
          change 0 ≤ homogExt u (-x : Sph n).1
          rw [homogExt_coe]; exact (hpos (-x)).le
        exact add_nonneg h1 h2))

lemma innerSupportFun_convexBodyOfConvexOnSphere {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u) (hpos : ∀ x : Sph n, 0 < u x) :
    (convexBodyOfConvexOnSphere hu hconv hpos).innerSupportFun = homogExt u :=
  ConvexBody.innerSupportFun_ofInnerSupportFun _ _ _

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_abs_le_pow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, |f i| ≤ B) : |∏ i ∈ s, f i| ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) hB

private lemma tendsto_finset_sum' {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_elemSymm_add_smul_id {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ LinearMap.elemSymm k (T + ε • (LinearMap.id : W →ₗ[ℝ] W))) (𝓝 0)
      (𝓝 (LinearMap.elemSymm k T)) := by
  let d := Module.finrank ℝ W
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ W = d)
  let lam := hT.eigenvalues (rfl : Module.finrank ℝ W = d)
  have hev (ε : ℝ) (i : Fin d) :
      (T + ε • (LinearMap.id : W →ₗ[ℝ] W)) (b i) = (lam i + ε) • b i := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hT.apply_eigenvectorBasis rfl i, add_smul]
    rfl
  have hfn (ε : ℝ) : LinearMap.elemSymm k (T + ε • (LinearMap.id : W →ₗ[ℝ] W)) =
      ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ I, (lam i + ε) :=
    LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis b (hev ε) k
  have h0 : LinearMap.elemSymm k T =
      ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ I, lam i :=
    LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis b
      (fun i ↦ hT.apply_eigenvectorBasis rfl i) k
  simp_rw [hfn, h0]
  refine tendsto_finset_sum' _ fun I _ ↦ ?_
  refine tendsto_finset_prod' I fun i _ ↦ ?_
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
  simpa only [add_zero] using (tendsto_const_nhds (x := lam i)).add hid

lemma tendsto_inner_newtonTensor_add_smul_id {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (k : ℕ) (w : W) :
    Tendsto (fun ε : ℝ ↦ ⟪LinearMap.newtonTensor k (T + ε • (LinearMap.id : W →ₗ[ℝ] W)) w, w⟫_ℝ)
      (𝓝 0) (𝓝 ⟪LinearMap.newtonTensor k T w, w⟫_ℝ) := by
  cases k with
  | zero => simp
  | succ k' =>
    let d := Module.finrank ℝ W
    let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ W = d)
    let lam := hT.eigenvalues (rfl : Module.finrank ℝ W = d)
    have hev (ε : ℝ) (i : Fin d) :
        (T + ε • (LinearMap.id : W →ₗ[ℝ] W)) (b i) = (lam i + ε) • b i := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hT.apply_eigenvectorBasis rfl i, add_smul]
      rfl
    have hexp (ε : ℝ) :
        ⟪LinearMap.newtonTensor (k' + 1) (T + ε • (LinearMap.id : W →ₗ[ℝ] W)) w, w⟫_ℝ =
          ∑ i : Fin d,
            (∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, (lam j + ε)) *
              ⟪b i, w⟫_ℝ ^ 2 := by
      let S := LinearMap.newtonTensor (k' + 1) (T + ε • (LinearMap.id : W →ₗ[ℝ] W))
      have hSw : S w = ∑ i : Fin d,
          (⟪b i, w⟫_ℝ * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, (lam j + ε)) • b i := by
        conv_lhs => rw [← b.sum_repr' w, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, LinearMap.newtonTensor_apply_of_orthonormalBasis b (hev ε) (Nat.succ_pos k') i,
          Nat.succ_sub_one, smul_smul]
      rw [hSw, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]; ring
    have h0 : ⟪LinearMap.newtonTensor (k' + 1) T w, w⟫_ℝ =
        ∑ i : Fin d,
          (∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) * ⟪b i, w⟫_ℝ ^ 2 := by
      simpa using hexp 0
    simp_rw [hexp, h0]
    refine tendsto_finset_sum' _ fun i _ ↦ ?_
    refine (tendsto_finset_sum' _ fun I _ ↦ ?_).mul tendsto_const_nhds
    refine tendsto_finset_prod' I fun j _ ↦ ?_
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    simpa only [add_zero] using (tendsto_const_nhds (x := lam j)).add hid

private def ambientNewtonSupport {n : ℕ} (u : Sph n → ℝ) : ℕ → Sph n → Euc n → Euc n
  | 0, _, _ => 0
  | m + 1, x, z =>
      elemSymmSupport m u x • z - fderiv ℝ (gradient (homogExt u)) x.1 (ambientNewtonSupport u m x z)

private lemma coe_newtonTensor_supportHessian_eq {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (m : ℕ) (x : Sph n) (v : (ℝ ∙ x.1)ᗮ) :
    ((LinearMap.newtonTensor m (supportHessian u x) v : (ℝ ∙ x.1)ᗮ) : Euc n) =
      ambientNewtonSupport u m x v.1 := by
  induction m with
  | zero => simp [ambientNewtonSupport]
  | succ m ih =>
    rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_smul,
      show ((supportHessian u x (LinearMap.newtonTensor m (supportHessian u x) v) : (ℝ ∙ x.1)ᗮ) :
          Euc n) = fderiv ℝ (gradient (homogExt u)) x.1
          ((LinearMap.newtonTensor m (supportHessian u x) v : (ℝ ∙ x.1)ᗮ) : Euc n) from
        coe_tangentialHessian_eq (contDiffOn_homogExt hu)
          (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc) (sphere_val_ne_zero x) _, ih]
    rfl

private lemma continuous_ambientNewtonSupport {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (m : ℕ) {z : Sph n → Euc n} (hz : Continuous z) :
    Continuous (fun x : Sph n ↦ ambientNewtonSupport u m x (z x)) := by
  have hfg : Continuous (fun x : Sph n ↦ fderiv ℝ (gradient (homogExt u)) x.1) :=
    (continuousOn_fderiv_gradient (contDiffOn_homogExt hu)).comp_continuous
      continuous_subtypeVal sphere_val_ne_zero
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact ((continuous_elemSymmSupport hu m).smul hz).sub (hfg.clm_apply ih)

lemma continuous_inner_newtonTensor_mgradient {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (k : ℕ) :
    Continuous (fun x : Sph n ↦
      ⟪LinearMap.newtonTensor k (supportHessian u x)
          (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)),
        TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)⟫_ℝ) := by
  have hw := continuous_coe_mgradient hu
  refine ((continuous_ambientNewtonSupport hu k hw).inner (𝕜 := ℝ) hw).congr fun x ↦ ?_
  change ⟪ambientNewtonSupport u k x _, _⟫_ℝ = _
  rw [← coe_newtonTensor_supportHessian_eq hu, Submodule.coe_inner]

private lemma supportHessian_add_const {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (ε : ℝ) (x : Sph n) :
    supportHessian (fun y : Sph n ↦ u y + ε) x =
      supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ) := by
  have heq : homogExt (fun y : Sph n ↦ u y + ε) = fun z ↦ homogExt u z + ε * ‖z‖ := by
    funext z; by_cases hz : z = 0
    · simp [homogExt, hz]
    · simp only [homogExt, hz, ↓reduceDIte]; ring
  have hnorm_c2 : ContDiffOn ℝ 2 (fun z : Euc n ↦ ‖z‖) ({0}ᶜ : Set (Euc n)) :=
    fun _ hz ↦ (contDiffAt_norm (n := 2) ℝ hz).contDiffWithinAt
  dsimp only [supportHessian]
  rw [heq, tangentialHessian_add_of_contDiffOn (contDiffOn_homogExt hu)
      (contDiffOn_const.mul hnorm_c2) (sphere_val_ne_zero x),
    tangentialHessian_const_mul_of_contDiffOn hnorm_c2 ε (sphere_val_ne_zero x),
    tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere x)]

private lemma exists_uniform_C2_bound {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ x : Sph n, |u x| ≤ M) ∧
      (∀ x : Sph n, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ≤ M) ∧
      (∀ (x : Sph n) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ i : Fin n,
        |(supportHessian_isSymmetric hu x).eigenvalues (finrank_orth_sphere_succ n x) i + ε| ≤
          M + 1) := by
  have h2 := contDiffOn_homogExt hu
  obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨Cg, hCg⟩ := isCompact_univ.exists_bound_of_continuousOn
    (TauCeti.Manifold.continuous_norm_sq_mgradient (hu.of_le one_le_two)).continuousOn
  obtain ⟨CH, hCH⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuousOn_fderiv_gradient h2).comp_continuous continuous_subtypeVal
      sphere_val_ne_zero).continuousOn
  refine ⟨max (max (|Cu| + 1) (|CH| + 1)) (|Cg| + 1), ?_, ?_, ?_, ?_⟩
  · have : 1 ≤ |Cu| + 1 := by linarith [abs_nonneg Cu]
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro x
    have h1 : |u x| ≤ Cu := by simpa [Real.norm_eq_abs] using hCu x (mem_univ x)
    exact h1.trans ((by linarith [le_abs_self Cu] : Cu ≤ |Cu| + 1).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · intro x
    have h1 : ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ≤ Cg := by
      have := hCg x (mem_univ x)
      rwa [Real.norm_of_nonneg (sq_nonneg _)] at this
    exact h1.trans ((by linarith [le_abs_self Cg] : Cg ≤ |Cg| + 1).trans (le_max_right _ _))
  · intro x ε hε0 hε1 i
    have hsym := supportHessian_isSymmetric hu x
    have hdim := finrank_orth_sphere_succ n x
    let b := hsym.eigenvectorBasis hdim
    let lam := hsym.eigenvalues hdim
    have hlam_abs : |lam i| ≤ max (max (|Cu| + 1) (|CH| + 1)) (|Cg| + 1) := by
      have hbi_eq : ⟪fderiv ℝ (gradient (homogExt u)) x.1 (b i).1, (b i).1⟫_ℝ = lam i := by
        rw [← inner_tangentialHessian_eq]
        change ⟪supportHessian u x (b i), b i⟫_ℝ = lam i
        rw [hsym.apply_eigenvectorBasis hdim i, real_inner_smul_left, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, one_pow, mul_one]; rfl
      have hnorm_bi : ‖(b i).1‖ = 1 := by rw [Submodule.norm_coe, b.orthonormal.1 i]
      have hle1 : |lam i| ≤ ‖fderiv ℝ (gradient (homogExt u)) x.1‖ := by
        rw [← hbi_eq]
        calc |⟪fderiv ℝ (gradient (homogExt u)) x.1 (b i).1, (b i).1⟫_ℝ|
            ≤ ‖fderiv ℝ (gradient (homogExt u)) x.1 (b i).1‖ * ‖(b i).1‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖fderiv ℝ (gradient (homogExt u)) x.1‖ * ‖(b i).1‖) * ‖(b i).1‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient (homogExt u)) x.1).le_opNorm _)
                (norm_nonneg _)
          _ = ‖fderiv ℝ (gradient (homogExt u)) x.1‖ := by rw [hnorm_bi, mul_one, mul_one]
      have hle2 : ‖fderiv ℝ (gradient (homogExt u)) x.1‖ ≤ CH := hCH x (mem_univ x)
      exact hle1.trans (hle2.trans ((by linarith [le_abs_self CH] : CH ≤ |CH| + 1).trans
        ((le_max_right _ _).trans (le_max_left _ _))))
    calc |lam i + ε| ≤ |lam i| + |ε| := abs_add_le _ _
      _ ≤ _ := add_le_add hlam_abs (by rwa [abs_of_nonneg hε0])

private lemma abs_elemSymm_add_smul_le {n : ℕ} {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u)
    {M : ℝ} (hM : 0 ≤ M)
    (hlam : ∀ (x : Sph n) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ i : Fin n,
      |(supportHessian_isSymmetric hu x).eigenvalues (finrank_orth_sphere_succ n x) i + ε| ≤
        M + 1)
    (m : ℕ) (x : Sph n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |LinearMap.elemSymm m
        (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))| ≤
      (n.choose m : ℝ) * (M + 1) ^ m := by
  have hsym := supportHessian_isSymmetric hu x
  have hdim := finrank_orth_sphere_succ n x
  let b := hsym.eigenvectorBasis hdim
  let lam := hsym.eigenvalues hdim
  have hev (i : Fin n) :
      (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) (b i) =
        (lam i + ε) • b i := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hsym.apply_eigenvectorBasis hdim i, add_smul]; rfl
  rw [LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis b hev m]
  calc |∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ I, (lam i + ε)|
      ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, |∏ i ∈ I, (lam i + ε)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (M + 1) ^ m := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        have hle := prod_abs_le_pow I (by linarith) (fun i _ ↦ hlam x hε0 hε1 i)
        rwa [(Finset.mem_powersetCard.mp hI).2] at hle
    _ = (n.choose m : ℝ) * (M + 1) ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

private lemma tendsto_integral_pow_mul_elemSymm_add_const {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (p m : ℕ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : Sph n, (u x + ε) ^ p *
        LinearMap.elemSymm m
          (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))
        ∂(volume : Measure (Euc n)).toSphere)
      (𝓝[>] 0)
      (𝓝 (∫ x : Sph n, u x ^ p * elemSymmSupport m u x ∂(volume : Measure (Euc n)).toSphere)) := by
  obtain ⟨M, hM1, hu_le, -, hlam⟩ := exists_uniform_C2_bound hu
  have hM0 : 0 ≤ M := by linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : Sph n ↦ (M + 1) ^ p * ((n.choose m : ℝ) * (M + 1) ^ m))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
    have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
    have hcont : Continuous (fun x : Sph n ↦ (u x + ε) ^ p *
        LinearMap.elemSymm m
          (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) :=
      (((hu.continuous.add (continuous_const (y := ε))).pow p).mul
        (continuous_elemSymmSupport huε m)).congr fun x ↦ by
          change (u x + ε) ^ p * LinearMap.elemSymm m (supportHessian (fun y ↦ u y + ε) x) = _
          rw [supportHessian_add_const hu ε x]
    exact hcont.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
        ((abs_add_le _ _).trans (add_le_add (hu_le x) (by rw [abs_of_pos hε.1]; exact hε.2.le))) p)
      (abs_elemSymm_add_smul_le hu hM0 hlam m x hε.1.le hε.2.le) (abs_nonneg _) (by positivity)
  · refine ae_of_all _ fun x ↦ ?_
    have h1 : Tendsto (fun ε : ℝ ↦ (u x + ε) ^ p) (𝓝[>] 0) (𝓝 (u x ^ p)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
      simpa only [add_zero] using
        (((tendsto_const_nhds (x := u x)).add hid).pow p).mono_left nhdsWithin_le_nhds
    exact h1.mul ((tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x) m).mono_left
      nhdsWithin_le_nhds)

private lemma tendsto_integral_mul_newtonTensor_add_const {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (k : ℕ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : Sph n, (u x + ε) *
        ⟪LinearMap.newtonTensor (k + 1)
            (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)),
          TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)⟫_ℝ
        ∂(volume : Measure (Euc n)).toSphere)
      (𝓝[>] 0)
      (𝓝 (∫ x : Sph n, u x *
        ⟪LinearMap.newtonTensor (k + 1) (supportHessian u x)
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)),
          TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)⟫_ℝ
        ∂(volume : Measure (Euc n)).toSphere)) := by
  obtain ⟨M, hM1, hu_le, hgr_le, hlam⟩ := exists_uniform_C2_bound hu
  have hM0 : 0 ≤ M := by linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : Sph n ↦ (M + 1) * ((n.choose k : ℝ) * (M + 1) ^ k * M))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
    have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
    have hcont := (hu.continuous.add (continuous_const (y := ε))).mul
      (continuous_inner_newtonTensor_mgradient huε (k + 1))
    exact (hcont.congr fun x ↦ by
      change (u x + ε) * ⟪LinearMap.newtonTensor (k + 1) (supportHessian (fun y ↦ u y + ε) x)
          (TauCeti.sphereTangentEquiv (n := n) x
            (TauCeti.Manifold.mgradient (𝓡 n) (fun y ↦ u y + ε) x)),
        TauCeti.sphereTangentEquiv (n := n) x
          (TauCeti.Manifold.mgradient (𝓡 n) (fun y ↦ u y + ε) x)⟫_ℝ = _
      rw [supportHessian_add_const hu ε x, TauCeti.Manifold.mgradient_add_const]).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans
        (add_le_add (hu_le x) (by rw [abs_of_pos hε.1]; exact hε.2.le)))
      ?_ (abs_nonneg _) (by positivity)
    have hsym := supportHessian_isSymmetric hu x
    have hdim := finrank_orth_sphere_succ n x
    let b := hsym.eigenvectorBasis hdim
    let lam := hsym.eigenvalues hdim
    let w := TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)
    have hev (i : Fin n) :
        (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) (b i) =
          (lam i + ε) • b i := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hsym.apply_eigenvectorBasis hdim i, add_smul]; rfl
    have hSw : LinearMap.newtonTensor (k + 1)
          (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) w =
        ∑ i : Fin n, (⟪b i, w⟫_ℝ *
          ∑ I ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ I, (lam j + ε)) • b i := by
      conv_lhs => rw [← b.sum_repr' w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.newtonTensor_apply_of_orthonormalBasis b hev (Nat.succ_pos k) i,
        Nat.succ_sub_one, smul_smul]
    rw [hSw, sum_inner]
    have hcoeff_le (i : Fin n) :
        |∑ I ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ I, (lam j + ε)| ≤
          (n.choose k : ℝ) * (M + 1) ^ k := by
      calc |∑ I ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ I, (lam j + ε)|
          ≤ ∑ I ∈ (Finset.univ.erase i).powersetCard k, |∏ j ∈ I, (lam j + ε)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _I ∈ (Finset.univ.erase i).powersetCard k, (M + 1) ^ k := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hle := prod_abs_le_pow I (by linarith) (fun j _ ↦ hlam x hε.1.le hε.2.le j)
            rwa [(Finset.mem_powersetCard.mp hI).2] at hle
        _ = (((Finset.univ.erase i).card.choose k : ℕ) : ℝ) * (M + 1) ^ k := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ (n.choose k : ℝ) * (M + 1) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Nat.choose_le_choose k (by simp)
    calc |∑ i : Fin n, ⟪(⟪b i, w⟫_ℝ *
            ∑ I ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ I, (lam j + ε)) • b i, w⟫_ℝ|
        ≤ ∑ i : Fin n, |⟪(⟪b i, w⟫_ℝ *
            ∑ I ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ I, (lam j + ε)) • b i, w⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ((n.choose k : ℝ) * (M + 1) ^ k) * ⟪b i, w⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [real_inner_smul_left, show ⟪b i, w⟫_ℝ * (∑ I ∈ (Finset.univ.erase i).powersetCard k,
              ∏ j ∈ I, (lam j + ε)) * ⟪b i, w⟫_ℝ =
              (∑ I ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ I, (lam j + ε)) *
                ⟪b i, w⟫_ℝ ^ 2 by ring, abs_mul, abs_pow, sq_abs]
          exact mul_le_mul_of_nonneg_right (hcoeff_le i) (sq_nonneg _)
      _ = ((n.choose k : ℝ) * (M + 1) ^ k) * ∑ i : Fin n, ⟪b i, w⟫_ℝ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((n.choose k : ℝ) * (M + 1) ^ k) * ‖w‖ ^ 2 := by
          congr 1
          have hnorm := b.sum_sq_norm_inner_right w
          simpa only [Real.norm_eq_abs, sq_abs] using hnorm
      _ ≤ (n.choose k : ℝ) * (M + 1) ^ k * M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [w, LinearIsometryEquiv.norm_map] using hgr_le x
  · refine ae_of_all _ fun x ↦ ?_
    have h1 : Tendsto (fun ε : ℝ ↦ u x + ε) (𝓝[>] 0) (𝓝 (u x)) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
      simpa only [add_zero] using
        ((tendsto_const_nhds (x := u x)).add hid).mono_left nhdsWithin_le_nhds
    exact h1.mul ((tendsto_inner_newtonTensor_add_smul_id (supportHessian_isSymmetric hu x) (k + 1)
      (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x))).mono_left
      nhdsWithin_le_nhds)

/-- **Squared-support Newton-tensor identity for positive convex `C²` functions on `S^n`**:
obtained by passing `ε → 0⁺` in `ConvexBody.neg_mul_integral_innerSupportFun_sq_elemSymm_succ_eq`
on `K_ε = K_u + closedBall 0 ε`. -/
theorem neg_mul_integral_sq_elemSymmSupport_succ_eq_of_isConvex {n : ℕ} (k : ℕ)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (hpos : ∀ x : Sph n, 0 < u x) :
    -((k + 1 : ℕ) : ℝ) *
        (∫ x : Sph n, u x ^ 2 * elemSymmSupport (k + 1) u x
          ∂(volume : Measure (Euc n)).toSphere) =
      -(∫ x : Sph n, u x ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ (LinearMap.newtonTensor (k + 1) (supportHessian u x))
          ∂(volume : Measure (Euc n)).toSphere) +
        2 * ∫ x : Sph n, u x *
          ⟪LinearMap.newtonTensor (k + 1) (supportHessian u x)
              (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)),
            TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)⟫_ℝ
          ∂(volume : Measure (Euc n)).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let K₀ : ConvexBody (Euc n) := convexBodyOfConvexOnSphere hu hconv hpos
  have hK₀_supp : K₀.innerSupportFun = homogExt u :=
    innerSupportFun_convexBodyOfConvexOnSphere hu hconv hpos
  have hK₀_c2 : ContDiffOn ℝ 2 K₀.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
    rw [hK₀_supp]; exact contDiffOn_homogExt hu
  have hKε (ε : ℝ) (hε : 0 < ε) :
      (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).IsC2Plus :=
    IsC2Plus.add_closedBall_of_contDiffOn hK₀_c2 0 hε
  have hsupp_ε (ε : ℝ) (hε : 0 < ε) (z : Euc n) :
      (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun z =
        homogExt u z + ε * ‖z‖ := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
      ← innerSupportFun_eq_supportFun_toDual, hK₀_supp, supportFun_closedBall]
    simp
  have hhess_ε (ε : ℝ) (hε : 0 < ε) (x : Sph n) :
      tangentialHessian (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun x.1 =
        supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ) := by
    have heq : (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun =
        homogExt (fun y : Sph n ↦ u y + ε) := by
      funext z; by_cases hz : z = 0
      · simp [homogExt, hz, innerSupportFun_zero]
      · rw [hsupp_ε ε hε z]; simp only [homogExt, hz, ↓reduceDIte]; ring
    rw [heq]
    exact supportHessian_add_const hu ε x
  have hmgrad_ε (ε : ℝ) (hε : 0 < ε) (x : Sph n) :
      TauCeti.Manifold.mgradient (𝓡 n)
          ((K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun ∘ Subtype.val) x =
        TauCeti.Manifold.mgradient (𝓡 n) u x := by
    have heq : ((K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun ∘ Subtype.val) =
        fun y : Sph n ↦ u y + ε := funext fun y ↦ by
      simp [hsupp_ε ε hε y.1, homogExt_coe, norm_eq_of_mem_sphere y]
    rw [heq, TauCeti.Manifold.mgradient_add_const]
  have htr_eq (x : Sph n) (ε : ℝ) :
      LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ
          (LinearMap.newtonTensor (k + 1)
            (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) =
        if k ≤ n then
          ((n - k : ℕ) : ℝ) *
            LinearMap.elemSymm k
              (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))
        else 0 := by
    have hsym_id : (ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)).IsSymmetric :=
      fun a b ↦ by simp [real_inner_smul_left, real_inner_smul_right]
    have hsym : (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)).IsSymmetric :=
      (supportHessian_isSymmetric hu x).add hsym_id
    have hdim := finrank_orth_sphere_succ n x
    split_ifs with hkn
    · rw [hsym.trace_newtonTensor_succ (hkn.trans_eq hdim.symm), hdim]
    · rw [hsym.newtonTensor_eq_zero_of_gt (by omega), map_zero]
  have htr_int_eq (ε : ℝ) :
      (∫ x : Sph n, (u x + ε) ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ
            (LinearMap.newtonTensor (k + 1)
              (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) ∂σ) =
        if k ≤ n then
          ((n - k : ℕ) : ℝ) * ∫ x : Sph n, (u x + ε) ^ 3 *
            LinearMap.elemSymm k
              (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) ∂σ
        else 0 := by
    simp_rw [htr_eq]
    split_ifs with hkn
    · rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    · simp
  have htr_int0 :
      (∫ x : Sph n, u x ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ (LinearMap.newtonTensor (k + 1) (supportHessian u x)) ∂σ) =
        if k ≤ n then
          ((n - k : ℕ) : ℝ) * ∫ x : Sph n, u x ^ 3 * elemSymmSupport k u x ∂σ
        else 0 := by
    simpa [elemSymmSupport] using htr_int_eq 0
  have hlim_tr :
      Tendsto (fun ε : ℝ ↦ ∫ x : Sph n, (u x + ε) ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ
            (LinearMap.newtonTensor (k + 1)
              (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) ∂σ)
        (𝓝[>] 0)
        (𝓝 (∫ x : Sph n, u x ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ (LinearMap.newtonTensor (k + 1) (supportHessian u x)) ∂σ)) := by
    simp_rw [htr_int_eq, htr_int0]
    split_ifs with hkn
    · exact (tendsto_integral_pow_mul_elemSymm_add_const hu 3 k).const_mul _
    · exact tendsto_const_nhds
  have hL := (tendsto_integral_pow_mul_elemSymm_add_const hu 2 (k + 1)).const_mul (-((k + 1 : ℕ) : ℝ))
  have hR := hlim_tr.neg.add ((tendsto_integral_mul_newtonTensor_add_const hu k).const_mul 2)
  have hev : (fun ε : ℝ ↦ -((k + 1 : ℕ) : ℝ) * ∫ x : Sph n, (u x + ε) ^ 2 *
        LinearMap.elemSymm (k + 1)
          (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) ∂σ) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ -(∫ x : Sph n, (u x + ε) ^ 3 *
          LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ
            (LinearMap.newtonTensor (k + 1)
              (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) ∂σ) +
        2 * ∫ x : Sph n, (u x + ε) *
          ⟪LinearMap.newtonTensor (k + 1)
              (supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))
              (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)),
            TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)⟫_ℝ ∂σ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hbase := neg_mul_integral_innerSupportFun_sq_elemSymm_succ_eq k (hKε ε hε)
    have hval (x : Sph n) :
        (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun x.1 = u x + ε := by
      rw [hsupp_ε ε hε x.1, homogExt_coe, norm_eq_of_mem_sphere x, mul_one]
    simp_rw [hval, hhess_ε ε hε, hmgrad_ε ε hε] at hbase
    exact hbase
  exact tendsto_nhds_unique (hL.congr' hev) hR

/-! ### Ball characterizations (with or without `0 ∈ interior K`) -/

/-- If `1 ≤ n`, `K` is `C²_+`, and its support function is constant `r` on `S^n` (with NO a priori
sign assumption on `h`), then `0 < r` and `K = closedBall 0 r`. -/
theorem eq_closedBall_of_innerSupportFun_eq_const_of_isC2Plus {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) {r : ℝ}
    (hsupp : ∀ x : Sph n, K.innerSupportFun x.1 = r) :
    ∃ hr : 0 < r,
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨p, hp⟩ := hK.interior_nonempty hdim
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let x₀ := northPole n
  have hmem₁ : p + (δ / 2 : ℝ) • x₀.1 ∈ (K : Set (Euc n)) := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul (δ / 2 : ℝ) x₀.1,
      norm_eq_of_mem_sphere x₀, mul_one, Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ)
  have hmem₂ : p + (δ / 2 : ℝ) • (-x₀.1) ∈ (K : Set (Euc n)) := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul (δ / 2 : ℝ) (-x₀.1),
      norm_neg, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ)
  have h1 := K.inner_le_innerSupportFun x₀.1 hmem₁
  have h2 := K.inner_le_innerSupportFun (-x₀.1) hmem₂
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x₀, one_pow, mul_one, hsupp x₀] at h1
  rw [inner_add_left, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_neg, norm_eq_of_mem_sphere x₀, one_pow, mul_one,
    show (-x₀.1 : Euc n) = (-x₀ : Sph n).1 from rfl, hsupp (-x₀)] at h2
  have hr : 0 < r := by linarith
  have hK_eq : K = ConvexBody.closedBall (0 : Euc n) r hr.le := by
    rw [eq_iff_innerSupportFun_eq]; ext z
    by_cases hz : z = 0
    · subst hz; simp [innerSupportFun_zero]
    · conv_lhs => rw [← norm_smul_unitDir hz]
      rw [K.innerSupportFun_smul_of_nonneg _ (norm_nonneg z), hsupp (unitDir hz),
        innerSupportFun_eq_supportFun_toDual, supportFun_closedBall]
      simp [mul_comm]
  have hcoe : (K : Set (Euc n)) = Metric.closedBall 0 r := by
    rw [hK_eq, coe_closedBall]
  exact ⟨hr, hK_eq, hcoe, by rw [hcoe, frontier_closedBall 0 hr.ne']⟩

/-- If `1 ≤ n`, `K` is `C²_+`, and `∇̄ h ≡ 0` on `S^n` (with NO a priori sign assumption on `h`),
then `K` is an origin-centered Euclidean ball of positive radius. -/
theorem eq_closedBall_of_mgradient_innerSupportFun_eq_zero_of_isC2Plus {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (hgrad : ∀ x : Sph n,
      TauCeti.Manifold.mgradient (𝓡 n) (K.innerSupportFun ∘ Subtype.val) x = 0) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  have hh1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (K.innerSupportFun ∘ Subtype.val) :=
    (contMDiff_comp_coe_sphere_of_contDiffOn (isC2Plus_iff.mp hK).1).of_le one_le_two
  obtain ⟨r, hr_eq⟩ := eq_const_of_mgradient_eq_zero_sphere hn hh1 hgrad
  exact ⟨r, eq_closedBall_of_innerSupportFun_eq_const_of_isC2Plus hn hK hr_eq⟩

end NonHomogeneousCurvature
