/-
  Bridge between smooth strictly convex bodies `K.IsSmoothStrictlyConvex` and
  `HypersurfaceRigidity.heintzeKarcher_inequality`, establishing the Gauss-map surface area
  formula and Lemma 3.2 (`\label{HK reformulation}`):
      ∫_{S^n} (Δ̄h / K) dσ ≥ 0
  with NO sign assumption on `h`.
-/
import NonHomogeneousCurvature.Background
import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
import PaperLib.Geometry.HypersurfaceRigidity.HeintzeKarcherAlmgren
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.MeasureTheory.Function.Coarea.Lipschitz

noncomputable section

open Bundle Filter HypersurfaceRigidity Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

namespace NonHomogeneousCurvature

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Polar defining function, outward normal, and mean curvature of `interior K` -/

section PolarGeometry

private lemma gradient_innerSupportFun_unit {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    {z : Euc n} (hz : z ≠ 0) :
    gradient K.innerSupportFun z = gradient K.innerSupportFun (unitDir hz : Euc n) := by
  conv_lhs => rw [← norm_smul_unitDir hz]
  exact gradient_smul_of_pos (isC2Plus_iff.mp hK).1
    (fun w _ hc ↦ K.innerSupportFun_smul_of_nonneg w hc)
    (sphere_val_ne_zero (unitDir hz)) (norm_pos_iff.mpr hz)

private lemma exists_lipschitz_innerSupportFun {n : ℕ} (K : ConvexBody (Euc n)) :
    ∃ R : NNReal, LipschitzWith R K.innerSupportFun := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc n)).mp K.isCompact.isBounded
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (mem_closedBall_zero_iff.mp (hR hx₀))
  have hbound : ∀ v : Euc n, K.innerSupportFun v ≤ R * ‖v‖ := fun v ↦
    K.innerSupportFun_le_iff.mpr fun w hw ↦
      (real_inner_le_norm w v).trans
        (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hR hw)) (norm_nonneg v))
  refine ⟨⟨R, hR0⟩, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : K.innerSupportFun a - K.innerSupportFun b ≤ R * ‖a - b‖ := by
    have hs := K.innerSupportFun_add_le b (a - b)
    rw [add_sub_cancel] at hs
    linarith [hbound (a - b)]
  have h2 : K.innerSupportFun b - K.innerSupportFun a ≤ R * ‖a - b‖ := by
    have hs := K.innerSupportFun_add_le a (b - a)
    rw [add_sub_cancel] at hs
    have hb := hbound (b - a)
    rw [norm_sub_rev] at hb
    linarith
  change |K.innerSupportFun a - K.innerSupportFun b| ≤ R * ‖a - b‖
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma elemSymm_eq_det_of_finrank {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {m : ℕ} (hm : Module.finrank ℝ W = m) (T : W →ₗ[ℝ] W) :
    LinearMap.elemSymm m T = LinearMap.det T := by
  subst hm; exact LinearMap.elemSymm_finrank T

lemma continuous_gaussCurvature {n : ℕ} {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) :
    Continuous (fun u : Sph n ↦ K.gaussCurvature u) := by
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
  have hu2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (K.innerSupportFun ∘ Subtype.val) :=
    contMDiff_comp_coe_sphere_of_contDiffOn hK2
  have hdet : Continuous (fun u : Sph n ↦
      LinearMap.det (tangentialHessian K.innerSupportFun u.1)) := by
    have := continuous_elemSymmSupport hu2 n
    refine this.congr fun u ↦ ?_
    change LinearMap.elemSymm n (supportHessian (K.innerSupportFun ∘ Subtype.val) u) = _
    rw [supportHessian_innerSupportFun, elemSymm_eq_det_of_finrank (finrank_orth_sphere_succ n u)]
  refine (hdet.inv₀ fun u ↦ (hK.det_tangentialHessian_pos u).ne').congr fun u ↦ ?_
  dsimp only [Pi.inv_apply]
  rw [hK.det_tangentialHessian_eq_inv_gaussCurvature u, inv_inv]

private lemma polarSupport_mem_interior_iff {n : ℕ} {K : ConvexBody (Euc n)}
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (y : Euc n) :
    y ∈ interior (K : Set (Euc n)) ↔ (K.polarBody h0).innerSupportFun y < 1 := by
  let ρ := (K.polarBody h0).innerSupportFun
  have hgauge : ∀ z : Euc n, gauge (K : Set (Euc n)) z = ρ z :=
    K.gauge_eq_innerSupportFun_polarBody h0
  have hle_of_mem : ∀ z ∈ (K : Set (Euc n)), ρ z ≤ 1 := fun z hz ↦ by
    refine (K.polarBody h0).innerSupportFun_le_iff.mpr fun w hw ↦ ?_
    rw [real_inner_comm]
    exact mem_polarBody.mp hw z hz
  have hmem_of_lt : ∀ z : Euc n, ρ z < 1 → z ∈ (K : Set (Euc n)) := fun z hz ↦ by
    rw [← hgauge z] at hz
    have h0K : (0 : Euc n) ∈ (K : Set (Euc n)) := interior_subset h0
    have hbal : Absorbent ℝ (K : Set (Euc n)) :=
      absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
    exact setOfPred_gauge_lt_one_subset_self K.convex h0K hbal hz
  have hρ_cont : Continuous ρ := by
    obtain ⟨R, hlip⟩ := exists_lipschitz_innerSupportFun (K.polarBody h0)
    exact hlip.continuous
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · subst hy0; simp [innerSupportFun_zero]
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set ε : ℝ := δ / (2 * ‖y‖)
      have hε : 0 < ε := by positivity
      have hmem : (1 + ε) • y ∈ (K : Set (Euc n)) := hball (by
        rw [mem_ball, dist_eq_norm, show (1 + ε) • y - y = ε • y by module, norm_smul,
          Real.norm_of_nonneg hε.le]
        simp only [ε]; field_simp [hypos.ne']; linarith)
      have hle := hle_of_mem _ hmem
      dsimp only [ρ] at hle
      rw [(K.polarBody h0).innerSupportFun_smul_of_nonneg y (by linarith)] at hle
      have hρ_pos : 0 < ρ y :=
        ((K.polarBody h0).innerSupportFun_pos_iff (K.zero_mem_interior_polarBody h0)).mpr hy0
      nlinarith
  · intro hlt
    have hopen : IsOpen {z : Euc n | ρ z < 1} := isOpen_lt hρ_cont continuous_const
    exact interior_maximal (fun z hz ↦ hmem_of_lt z hz) hopen hlt

private lemma frontier_interior_eq_frontier_convexBody {n : ℕ} {K : ConvexBody (Euc n)}
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    frontier (interior (K : Set (Euc n))) = frontier (K : Set (Euc n)) := by
  have hcl : closure (interior (K : Set (Euc n))) = (K : Set (Euc n)) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩, K.isClosed.closure_eq]
  rw [frontier, interior_interior, hcl, frontier, K.isClosed.closure_eq]

private lemma polarSupport_eq_one_iff_mem_frontier_interior {n : ℕ} {K : ConvexBody (Euc n)}
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (y : Euc n) :
    y ∈ frontier (interior (K : Set (Euc n))) ↔ (K.polarBody h0).innerSupportFun y = 1 := by
  rw [frontier_interior_eq_frontier_convexBody h0,
    ← gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h0),
    K.gauge_eq_innerSupportFun_polarBody h0 y]

private lemma gradient_polarSupport_at_gradient {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) (u : Sph n) :
    gradient (K.polarBody h0).innerSupportFun (gradient K.innerSupportFun u.1) =
      (K.innerSupportFun u.1)⁻¹ • u.1 := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  have hKp : (K.polarBody h0).IsSmoothStrictlyConvex := hK.polarBody hdim h0
  have hgrad_ne : gradient K.innerSupportFun u.1 ≠ 0 := by
    intro h0g
    have h1 := polarBody_innerSupportFun_gradient hK h0 u
    rw [h0g, innerSupportFun_zero] at h1
    norm_num at h1
  have hpg : (K.polarGaussDir hK.isC2Plus h0 u : Euc n) =
      ‖gradient K.innerSupportFun u.1‖⁻¹ • gradient K.innerSupportFun u.1 :=
    coe_polarGaussDir hK.isC2Plus h0 u
  have hunit : gradient (K.polarBody h0).innerSupportFun (gradient K.innerSupportFun u.1) =
      gradient (K.polarBody h0).innerSupportFun (K.polarGaussDir hK.isC2Plus h0 u : Euc n) := by
    have h1 := gradient_innerSupportFun_unit hKp.isC2Plus hgrad_ne
    have hdir : (unitDir hgrad_ne : Euc n) = (K.polarGaussDir hK.isC2Plus h0 u : Euc n) := by
      rw [hpg]; rfl
    rwa [hdir] at h1
  rw [hunit, polarBody_gradient_polarGaussDir hK hdim h0 u]

private lemma isC2BoundedOpen_interior_of_isSmoothStrictlyConvex {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    IsC2BoundedOpen n (interior (K : Set (Euc n))) := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  have hKp : (K.polarBody h0).IsSmoothStrictlyConvex := hK.polarBody hdim h0
  let ρ := (K.polarBody h0).innerSupportFun
  refine ⟨isOpen_interior, K.isCompact.isBounded.subset interior_subset, ⟨0, h0⟩, fun x hx ↦ ?_⟩
  have hx_ne : x ≠ 0 := fun hzero ↦ hx.2 (by rw [interior_interior, hzero]; exact h0)
  have hx_fr : x ∈ frontier (K : Set (Euc n)) :=
    (frontier_interior_eq_frontier_convexBody h0) ▸ hx
  rw [hK.isC2Plus.frontier_eq_image_gradient hdim] at hx_fr
  obtain ⟨u, -, rfl⟩ := hx_fr
  refine ⟨({0}ᶜ : Set (Euc n)), isClosed_singleton.isOpen_compl, hx_ne,
    fun y ↦ ρ y - 1, (isC2Plus_iff.mp hKp.isC2Plus).1.sub contDiffOn_const,
    fun y _ ↦ by rw [polarSupport_mem_interior_iff h0 y, sub_lt_zero],
    fun y _ ↦ by rw [polarSupport_eq_one_iff_mem_frontier_interior h0 y, sub_eq_zero], ?_⟩
  have hgrad_sub : gradient (fun y : Euc n ↦ ρ y - 1) (gradient K.innerSupportFun u.1) =
      gradient ρ (gradient K.innerSupportFun u.1) := by
    have hd : DifferentiableAt ℝ ρ (gradient K.innerSupportFun u.1) :=
      ((isC2Plus_iff.mp hKp.isC2Plus).1.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt (by simp)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (HasFDerivAt.sub_const (1 : ℝ) (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt))).gradient
  rw [hgrad_sub, gradient_polarSupport_at_gradient hn hK h0 u]
  have hhu_pos : 0 < K.innerSupportFun u.1 := (zero_mem_interior_iff_forall_sphere_pos K).mp h0 u
  exact smul_ne_zero (inv_ne_zero hhu_pos.ne') (sphere_val_ne_zero u)

private lemma tangentialTrace_eq_sum_orthonormalBasis {n : ℕ}
    (L : Euc n →L[ℝ] Euc n) {u : Euc n} (hu : ‖u‖ = 1)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ u)ᗮ) :
    (∑ i : Fin (n + 1), inner ℝ (L (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ))) -
      inner ℝ (L u) u =
      ∑ j : Fin n, inner ℝ (L (b j : Euc n)) (b j : Euc n) := by
  have hsum_e : ∀ w : Euc n,
      ∑ i : Fin (n + 1), inner ℝ w (EuclideanSpace.single i (1 : ℝ)) •
        EuclideanSpace.single i (1 : ℝ) = w := fun w ↦ by
    ext k; simp [Pi.single_apply]
  have hmem_orth (x : Euc n) : x - inner ℝ u x • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]
  have hdecomp : ∀ x : Euc n,
      x = inner ℝ u x • u + ∑ j : Fin n, inner ℝ (b j : Euc n) x • (b j : Euc n) := fun x ↦ by
    let p : (ℝ ∙ u)ᗮ := ⟨x - inner ℝ u x • u, hmem_orth x⟩
    have hrep := congrArg (ℝ ∙ u)ᗮ.subtype (b.sum_repr' p)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrep
    have hrep' : (∑ j : Fin n, inner ℝ (b j : Euc n) x • (b j : Euc n)) =
        x - inner ℝ u x • u := by
      change (∑ j : Fin n, inner ℝ (b j : Euc n) x • (b j : Euc n)) = (p : Euc n)
      rw [← hrep]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (b j : Euc n)) ?_
      change ⟪(b j : Euc n), x⟫_ℝ = ⟪(b j : Euc n), x - ⟪u, x⟫_ℝ • u⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).property, mul_zero, sub_zero]
    rw [hrep', add_sub_cancel]
  have hterm (i : Fin (n + 1)) :
      inner ℝ (L (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (L (inner ℝ u (EuclideanSpace.single i (1 : ℝ)) •
          EuclideanSpace.single i (1 : ℝ))) u +
        ∑ j : Fin n, inner ℝ (L (inner ℝ (b j : Euc n) (EuclideanSpace.single i (1 : ℝ)) •
          EuclideanSpace.single i (1 : ℝ))) (b j : Euc n) := by
    let ei := EuclideanSpace.single i (1 : ℝ)
    calc inner ℝ (L ei) ei
        = inner ℝ (L ei) (inner ℝ u ei • u +
            ∑ j : Fin n, inner ℝ (b j : Euc n) ei • (b j : Euc n)) := by rw [← hdecomp ei]
      _ = _ := by
          rw [inner_add_right, inner_sum, real_inner_smul_right, map_smul, real_inner_smul_left]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_right, map_smul, real_inner_smul_left]
  have hsum_all :
      ∑ i : Fin (n + 1), inner ℝ (L (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (L u) u + ∑ j : Fin n, inner ℝ (L (b j : Euc n)) (b j : Euc n) := by
    simp_rw [hterm, Finset.sum_add_distrib]; congr 1
    · rw [← sum_inner, ← map_sum, hsum_e u]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sum_inner, ← map_sum, hsum_e (b j : Euc n)]
  linarith

private lemma hasFDerivAt_inv_norm_smul_apply {n : ℕ} (u : Sph n) (w : (ℝ ∙ u.1)ᗮ) :
    fderiv ℝ (fun z : Euc n ↦ ‖z‖⁻¹ • z) u.1 w.1 = w.1 := by
  have hu_ne : u.1 ≠ 0 := sphere_val_ne_zero u
  have hu_norm : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  have hnorm_fd : HasFDerivAt (fun z : Euc n ↦ ‖z‖) (innerSL ℝ u.1) u.1 := by
    have h1 := (Real.hasDerivAt_sqrt (by rw [hu_norm]; norm_num : ‖u.1‖ ^ 2 ≠ 0)).comp_hasFDerivAt
      u.1 (hasStrictFDerivAt_norm_sq u.1).hasFDerivAt
    have hfun : (fun z : Euc n ↦ Real.sqrt (‖z‖ ^ 2)) = fun z : Euc n ↦ ‖z‖ :=
      funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
    change HasFDerivAt (fun z : Euc n ↦ Real.sqrt (‖z‖ ^ 2)) _ u.1 at h1
    rw [hfun, Real.sqrt_sq (norm_nonneg _), hu_norm] at h1
    convert h1 using 1
    ext v; simp [nsmul_eq_mul]
  have hinv_fd : HasFDerivAt (fun z : Euc n ↦ ‖z‖⁻¹) (-(innerSL ℝ u.1)) u.1 := by
    have h1 := (hasDerivAt_inv (by rw [hu_norm]; exact one_ne_zero)).comp_hasFDerivAt u.1 hnorm_fd
    change HasFDerivAt (fun z : Euc n ↦ ‖z‖⁻¹) _ u.1 at h1
    convert h1 using 1
    ext v; simp [hu_norm]
  have hsmul_fd : HasFDerivAt (fun z : Euc n ↦ ‖z‖⁻¹ • z)
      (‖u.1‖⁻¹ • ContinuousLinearMap.id ℝ (Euc n) + (-(innerSL ℝ u.1)).smulRight u.1) u.1 :=
    hinv_fd.smul (hasFDerivAt_id u.1)
  rw [hsmul_fd.fderiv]
  simp [hu_norm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2]

/-- Outward unit normal `ν(y) = ‖∇h_{K°}(y)‖⁻¹ • ∇h_{K°}(y)` and unnormalized mean curvature
`H(y) = tr_{ν^⊥}(Dν(y))` for `Ω = interior K`, satisfying `HasMeanCurvature`,
`H(∇h_K(u)) = ∑_i λ_i⁻¹ > 0`, and the AM–HM bound `n² ≤ (Δ̄h + n h) * H(∇h)`. -/
private lemma exists_hasMeanCurvature_interior_convexBody {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    let Ω : Set (Euc n) := interior (K : Set (Euc n))
    let ρ := (K.polarBody h0).innerSupportFun
    let ν : Euc n → Euc n := fun y ↦ ‖gradient ρ y‖⁻¹ • gradient ρ y
    let H : Euc n → ℝ := fun y ↦
      (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ ν y (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ))) -
        inner ℝ (fderiv ℝ ν y (ν y)) (ν y)
    HasMeanCurvature Ω ν H ∧
      (∀ u : Sph n, ν (gradient K.innerSupportFun u.1) = u.1) ∧
      (∀ u : Sph n, 0 < H (gradient K.innerSupportFun u.1)) ∧
      (∀ u : Sph n, (n : ℝ) ^ 2 ≤
        LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) *
          H (gradient K.innerSupportFun u.1)) ∧
      (∀ x ∈ frontier Ω, 0 < H x) ∧
      ContinuousOn H (frontier Ω) := by
  intro Ω ρ ν H
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  have hKp : (K.polarBody h0).IsSmoothStrictlyConvex := hK.polarBody hdim h0
  have hρ_c2 : ContDiffOn ℝ 2 ρ ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hKp.isC2Plus).1
  have hgradρ_c1 : ContDiffOn ℝ 1 (gradient ρ) ({0}ᶜ : Set (Euc n)) :=
    contDiffOn_gradient_of_contDiffOn (m := 1) hρ_c2
  have hgradρ_ne (y : Euc n) (hy : y ≠ 0) : gradient ρ y ≠ 0 := by
    intro h0g
    have hin := inner_gradient_self_eq hρ_c2 (fun z _ hc ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg z hc) hy
    rw [h0g, inner_zero_left] at hin
    have hpos : 0 < ρ y :=
      ((K.polarBody h0).innerSupportFun_pos_iff (K.zero_mem_interior_polarBody h0)).mpr hy
    linarith
  have hν_c1 : ContDiffOn ℝ 1 ν ({0}ᶜ : Set (Euc n)) :=
    ((hgradρ_c1.norm ℝ hgradρ_ne).inv fun y hy ↦ norm_ne_zero_iff.mpr (hgradρ_ne y hy)).smul
      hgradρ_c1
  have hν_grad (u : Sph n) : ν (gradient K.innerSupportFun u.1) = u.1 := by
    dsimp only [ν]
    rw [gradient_polarSupport_at_gradient hn hK h0 u]
    have hhu_pos : 0 < K.innerSupportFun u.1 := (zero_mem_interior_iff_forall_sphere_pos K).mp h0 u
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhu_pos.le), norm_eq_of_mem_sphere u,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hhu_pos.ne', one_smul]
  have hOut : IsOutwardUnitNormal Ω ν := by
    intro x hx
    have hx_ne : x ≠ 0 := fun hzero ↦ hx.2 (by rw [interior_interior, hzero]; exact h0)
    have hgx_ne : gradient ρ x ≠ 0 := hgradρ_ne x hx_ne
    have hgrad_sub : gradient (fun y : Euc n ↦ ρ y - 1) x = gradient ρ x := by
      have hd : DifferentiableAt ℝ ρ x :=
        (hρ_c2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt
          (by simp)
      exact (hasGradientAt_iff_hasFDerivAt.mpr
      (HasFDerivAt.sub_const (1 : ℝ) (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt))).gradient
    refine ⟨norm_inv_smul_eq_one hgx_ne, ({0}ᶜ : Set (Euc n)), isClosed_singleton.isOpen_compl,
      hx_ne, fun y ↦ ρ y - 1, hρ_c2.sub contDiffOn_const,
      fun y _ ↦ by rw [polarSupport_mem_interior_iff h0 y, sub_lt_zero],
      fun y _ ↦ by rw [polarSupport_eq_one_iff_mem_frontier_interior h0 y, sub_eq_zero],
      by rw [hgrad_sub]; exact hgx_ne, by dsimp only [ν]; rw [hgrad_sub]⟩
  have hH_mc : HasMeanCurvature Ω ν H := by
    refine ⟨hOut, fun x hx ↦ ?_⟩
    have hx_ne : x ≠ 0 := fun hzero ↦ hx.2 (by rw [interior_interior, hzero]; exact h0)
    exact ⟨({0}ᶜ : Set (Euc n)), isClosed_singleton.isOpen_compl, hx_ne, ν, hν_c1,
      fun _ _ ↦ rfl, rfl⟩
  -- Spectral formula for `H (gradient K.innerSupportFun u.1)`
  have hH_spec (u : Sph n) :
      0 < H (gradient K.innerSupportFun u.1) ∧
        (n : ℝ) ^ 2 ≤
          LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) *
            H (gradient K.innerSupportFun u.1) := by
    have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK.isC2Plus).1
    have hsym := tangentialHessian_isSymmetric hK2 (sphere_val_ne_zero u)
    have hdim_orth := finrank_orth_sphere_succ n u
    let b := hsym.eigenvectorBasis hdim_orth
    let lam := hsym.eigenvalues hdim_orth
    have hlam_pos (j : Fin n) : 0 < lam j := by
      have hpos := (isC2Plus_iff.mp hK.isC2Plus).2 u (b j) (b.orthonormal.ne_zero j)
      rw [← coe_tangentialHessian_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
          (sphere_val_ne_zero u) (b j), ← Submodule.coe_inner,
        hsym.apply_eigenvectorBasis hdim_orth j, real_inner_smul_left, real_inner_self_eq_norm_sq,
        b.orthonormal.1 j, one_pow, mul_one] at hpos
      exact hpos
    -- Differentiate `ν ∘ gradient h_K = fun z ↦ ‖z‖⁻¹ • z` on `{0}ᶜ` at `u.1`
    have hcomp_eq : (fun z : Euc n ↦ ν (gradient K.innerSupportFun z)) =ᶠ[𝓝 u.1]
        fun z : Euc n ↦ ‖z‖⁻¹ • z := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (sphere_val_ne_zero u)] with z hz
      rw [gradient_innerSupportFun_unit hK.isC2Plus hz, hν_grad (unitDir hz)]
      rfl
    have hgrad_ne : gradient K.innerSupportFun u.1 ≠ 0 := by
      intro h0g
      have h1 := polarBody_innerSupportFun_gradient hK h0 u
      rw [h0g, innerSupportFun_zero] at h1; norm_num at h1
    have hν_diff : DifferentiableAt ℝ ν (gradient K.innerSupportFun u.1) :=
      (hν_c1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hgrad_ne)).differentiableAt
        one_ne_zero
    have hg_diff : DifferentiableAt ℝ (gradient K.innerSupportFun) u.1 :=
      differentiableAt_gradient_of_contDiffOn hK2 (sphere_val_ne_zero u)
    have hchain := (hν_diff.hasFDerivAt.comp u.1 hg_diff.hasFDerivAt).fderiv
    have hD_inv (j : Fin n) :
        fderiv ℝ ν (gradient K.innerSupportFun u.1) (b j : Euc n) = (lam j)⁻¹ • (b j : Euc n) := by
      have h1 : fderiv ℝ (fun z : Euc n ↦ ν (gradient K.innerSupportFun z)) u.1 (b j : Euc n) =
          (b j : Euc n) := by
        rw [hcomp_eq.fderiv_eq, hasFDerivAt_inv_norm_smul_apply u (b j)]
      rw [show (fun z : Euc n ↦ ν (gradient K.innerSupportFun z)) = ν ∘ gradient K.innerSupportFun
        from rfl, hchain, ContinuousLinearMap.comp_apply,
        ← coe_tangentialHessian_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
          (sphere_val_ne_zero u) (b j),
        hsym.apply_eigenvectorBasis hdim_orth j] at h1
      change fderiv ℝ ν (gradient K.innerSupportFun u.1) (lam j • (b j : Euc n)) = (b j : Euc n) at h1
      rw [map_smul] at h1
      have h2 := congrArg (fun v : Euc n ↦ (lam j)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ (hlam_pos j).ne'] using h2
    have hH_eq : H (gradient K.innerSupportFun u.1) = ∑ j : Fin n, (lam j)⁻¹ := by
      dsimp only [H]
      rw [hν_grad u,
        tangentialTrace_eq_sum_orthonormalBasis (fderiv ℝ ν (gradient K.innerSupportFun u.1))
          (norm_eq_of_mem_sphere u) b]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hD_inv j, real_inner_smul_left, real_inner_self_eq_norm_sq, Submodule.norm_coe,
        b.orthonormal.1 j, one_pow, mul_one]
    have hσ1_eq : LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) =
        ∑ j : Fin n, lam j := by
      rw [LinearMap.elemSymm_one, LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym.apply_eigenvectorBasis hdim_orth j, real_inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]; rfl
    refine ⟨?_, ?_⟩
    · rw [hH_eq]
      exact Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hlam_pos j))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    · rw [hσ1_eq, hH_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j ↦ Real.sqrt (lam j)) (fun j ↦ (Real.sqrt (lam j))⁻¹)
      have hleft : ∑ j : Fin n, Real.sqrt (lam j) * (Real.sqrt (lam j))⁻¹ = (n : ℝ) := by
        have h1 : ∀ j : Fin n, Real.sqrt (lam j) * (Real.sqrt (lam j))⁻¹ = 1 := fun j ↦
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos j)).ne'
        simp [h1]
      have hr1 : ∑ j : Fin n, Real.sqrt (lam j) ^ 2 = ∑ j : Fin n, lam j :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hlam_pos j).le
      have hr2 : ∑ j : Fin n, ((Real.sqrt (lam j))⁻¹) ^ 2 = ∑ j : Fin n, (lam j)⁻¹ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, Real.sq_sqrt (hlam_pos j).le]
      rw [hleft, hr1, hr2] at hcs
      exact hcs
  have hH_pos_fr : ∀ x ∈ frontier Ω, 0 < H x := by
    intro x hx
    have hx_fr : x ∈ frontier (K : Set (Euc n)) :=
      (frontier_interior_eq_frontier_convexBody h0) ▸ hx
    rw [hK.isC2Plus.frontier_eq_image_gradient hdim] at hx_fr
    obtain ⟨u, -, rfl⟩ := hx_fr
    exact (hH_spec u).1
  have hH_cont : ContinuousOn H (frontier Ω) := by
    have hsub : frontier Ω ⊆ ({0}ᶜ : Set (Euc n)) := fun x hx hzero ↦
      hx.2 (by rw [interior_interior, hzero]; exact h0)
    have hfd_cont : ContinuousOn (fun y : Euc n ↦ fderiv ℝ ν y) ({0}ᶜ : Set (Euc n)) :=
      hν_c1.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
    have hH_open : ContinuousOn H ({0}ᶜ : Set (Euc n)) := by
      have hsum : ∀ s : Finset (Fin (n + 1)), ContinuousOn (fun y : Euc n ↦
          ∑ i ∈ s, inner ℝ (fderiv ℝ ν y (EuclideanSpace.single i (1 : ℝ)))
            (EuclideanSpace.single i (1 : ℝ))) ({0}ᶜ : Set (Euc n)) := fun s ↦
        Finset.induction_on s continuousOn_const fun a s ha ih ↦ by
          simp_rw [Finset.sum_insert ha]
          exact ((hfd_cont.clm_apply continuousOn_const).inner continuousOn_const).add ih
      exact (hsum Finset.univ).sub
        ((hfd_cont.clm_apply hν_c1.continuousOn).inner hν_c1.continuousOn)
    exact hH_open.mono hsub
  exact ⟨hH_mc, hν_grad, fun u ↦ (hH_spec u).1, fun u ↦ (hH_spec u).2, hH_pos_fr, hH_cont⟩

end PolarGeometry

/-! ### Section 2: Zero-chart Gauss-map surface area formula via coarea + polar change of variables -/

section GaussMapAreaFormula

private lemma lintegral_smul_euclideanHausdorffMeasure {n : ℕ} {s : Set (Euc n)}
    {r : ℝ} (hr : 0 < r) {w : Euc n → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ y in r • s, w y ∂μHE[n] = ENNReal.ofReal (r ^ n) * ∫⁻ x in s, w (r • x) ∂μHE[n] := by
  let e : Euc n ≃ₜ Euc n := Homeomorph.smulOfNeZero r hr.ne'
  have hmap : Measure.map e (μHE[n].restrict s) =
      ENNReal.ofReal (r ^ n)⁻¹ • μHE[n].restrict (r • s) := by
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht),
      smul_apply, Measure.restrict_apply ht, smul_eq_mul]
    have hpre : t ∩ r • s = r • (e ⁻¹' t ∩ s) := by
      ext y; constructor
      · rintro ⟨hyt, x, hxs, rfl⟩
        exact ⟨x, ⟨by simpa [e] using hyt, hxs⟩, rfl⟩
      · rintro ⟨x, ⟨hxt, hxs⟩, rfl⟩
        exact ⟨by simpa [e] using hxt, ⟨x, hxs, rfl⟩⟩
    have hpow : ((‖r‖₊ ^ n : NNReal) : ℝ≥0∞) = ENNReal.ofReal (r ^ n) := by
      rw [ENNReal.ofReal_pow hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le, ENNReal.coe_pow]
      congr 1; exact congrArg ((↑) : NNReal → ℝ≥0∞) (Real.nnNorm_of_nonneg hr.le)
    rw [hpre, Measure.euclideanHausdorffMeasure_smul₀ n hr.ne', ENNReal.smul_def, smul_eq_mul,
      hpow, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n)),
      inv_mul_cancel₀ (pow_pos hr n).ne', ENNReal.ofReal_one, one_mul]
  have hl := MeasureTheory.lintegral_map hw e.measurable (μ := μHE[n].restrict s)
  rw [hmap, MeasureTheory.lintegral_smul_measure, smul_eq_mul] at hl
  have hmul := congrArg (fun a : ℝ≥0∞ ↦ ENNReal.ofReal (r ^ n) * a) hl
  dsimp only [e] at hmul
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
    mul_inv_cancel₀ (pow_pos hr n).ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

private lemma lintegral_shell_homog_zero {n : ℕ} {f : Sph n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in {z : Euc n | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1},
        (if hz : z = 0 then 0 else f (unitDir hz)) =
      (∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ n)) *
        ∫⁻ u : Sph n, f u ∂(volume : Measure (Euc n)).toSphere := by
  let S_shell : Set (Euc n) := {z : Euc n | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
  have hS_open : IsOpen S_shell :=
    (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_norm).inter
      (isOpen_lt continuous_norm (continuous_const (y := (1 : ℝ))))
  have hS_sub : S_shell ⊆ ({0}ᶜ : Set (Euc n)) := fun z hz h0 ↦ by
    have hz' : (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 := hz
    rw [Set.mem_singleton_iff.mp h0, norm_zero] at hz'; linarith [hz'.1]
  let I_r : Set (Ioi (0 : ℝ)) := {r : Ioi (0 : ℝ) | (1 / 2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1}
  have hI_meas : MeasurableSet I_r :=
    ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_subtypeVal).inter
      (isOpen_lt continuous_subtypeVal (continuous_const (y := (1 : ℝ))))).measurableSet
  let F : Sph n × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p ↦ f p.1 * I_r.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2
  have hmp := (volume : Measure (Euc n)).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Euc n) - 1 = n := by rw [finrank_euclideanSpace_fin]; omega
  rw [hdim] at hmp
  have hF_comp :
      (∫⁻ z in S_shell, (if hz : z = 0 then 0 else f (unitDir hz))) =
        ∫⁻ z : ({0}ᶜ : Set (Euc n)), F (homeomorphUnitSphereProd (Euc n) z)
          ∂((volume : Measure (Euc n)).comap Subtype.val) := by
    conv_lhs =>
      rw [← MeasureTheory.lintegral_indicator hS_open.measurableSet,
        ← MeasureTheory.restrict_compl_singleton (μ := (volume : Measure (Euc n))) 0,
        ← MeasureTheory.lintegral_subtype_comap (measurableSet_singleton (0 : Euc n)).compl]
    refine lintegral_congr fun z ↦ ?_
    have hz : (z : Euc n) ≠ 0 := z.2
    have hfst : (homeomorphUnitSphereProd (Euc n) z).1 = unitDir hz := by
      ext; simp [homeomorphUnitSphereProd, unitDir]
    have hsnd : ((homeomorphUnitSphereProd (Euc n) z).2 : ℝ) = ‖(z : Euc n)‖ := by
      simp [homeomorphUnitSphereProd]
    dsimp only [F, Set.indicator]
    by_cases hmem : (z : Euc n) ∈ S_shell
    · have hmemI : (homeomorphUnitSphereProd (Euc n) z).2 ∈ I_r := by
        change (1 / 2 : ℝ) < ((homeomorphUnitSphereProd (Euc n) z).2 : ℝ) ∧
          ((homeomorphUnitSphereProd (Euc n) z).2 : ℝ) < 1
        rw [hsnd]; exact hmem
      simp [hmem, hmemI, hz, hfst]
    · have hmemI : (homeomorphUnitSphereProd (Euc n) z).2 ∉ I_r := by
        intro hI
        apply hmem
        change (1 / 2 : ℝ) < ‖(z : Euc n)‖ ∧ ‖(z : Euc n)‖ < 1
        rw [← hsnd]; exact hI
      simp [hmem, hmemI]
  rw [hF_comp, hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F]
  have hprod :
      (∫⁻ p : Sph n × Ioi (0 : ℝ), F p
          ∂((volume : Measure (Euc n)).toSphere.prod (Measure.volumeIoiPow n))) =
        (∫⁻ u : Sph n, f u ∂(volume : Measure (Euc n)).toSphere) *
          (∫⁻ r : Ioi (0 : ℝ), I_r.indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂Measure.volumeIoiPow n) := by
    exact MeasureTheory.lintegral_prod_mul hf.aemeasurable
      (aemeasurable_const.indicator hI_meas)
  rw [hprod, mul_comm, MeasureTheory.lintegral_indicator hI_meas, MeasureTheory.setLIntegral_one]
  congr 1
  rw [Measure.volumeIoiPow, MeasureTheory.withDensity_apply _ hI_meas,
    ← MeasureTheory.lintegral_indicator hI_meas]
  have hind : (fun r : Ioi (0 : ℝ) ↦
      I_r.indicator (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((t : ℝ) ^ n)) r) =
      fun r : Ioi (0 : ℝ) ↦
        (Ioo (1 / 2 : ℝ) 1).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ n)) (r : ℝ) := by
    funext r
    by_cases hr : (1 / 2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1
    · have hrI : r ∈ I_r := hr
      have hrO : (r : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := hr
      rw [Set.indicator_of_mem hrI, Set.indicator_of_mem hrO]
    · have hrI : r ∉ I_r := hr
      have hrO : (r : ℝ) ∉ Ioo (1 / 2 : ℝ) 1 := hr
      rw [Set.indicator_of_notMem hrI, Set.indicator_of_notMem hrO]
  have hinter : Ioo (1 / 2 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (1 / 2 : ℝ) 1 :=
    Set.inter_eq_left.mpr fun t ht ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht.1
  rw [hind, MeasureTheory.lintegral_subtype_comap measurableSet_Ioi
      (fun t : ℝ ↦ (Ioo (1 / 2 : ℝ) 1).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ n)) t),
    MeasureTheory.lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, hinter]

private lemma lintegral_shell_polar_eq_coarea {n : ℕ}
    {K : ConvexBody (Euc n)} (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {g₀ : Euc n → ℝ} (hg₀_meas : Measurable g₀) :
    let ρ := (K.polarBody h0).innerSupportFun
    let S : Set (Euc n) := {y : Euc n | (1 / 2 : ℝ) < ρ y ∧ ρ y < 1}
    let w : Euc n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g₀ ((ρ y)⁻¹ • y))
    (∫⁻ y in S, ENNReal.ofReal (fderiv ℝ ρ y).adjoint.normDet * w y) =
      (∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ n)) *
        ∫⁻ x in frontier (interior (K : Set (Euc n))), ENNReal.ofReal (g₀ x) ∂μHE[n] := by
  intro ρ S w
  obtain ⟨Rρ, hρ_globLip⟩ := exists_lipschitz_innerSupportFun (K.polarBody h0)
  have hρ_cont : Continuous ρ := hρ_globLip.continuous
  have hρ_hom : ∀ z (c : ℝ), 0 ≤ c → ρ (c • z) = c * ρ z :=
    fun z _ hc ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg z hc
  have hρ_eq_one_iff : ∀ y : Euc n, y ∈ frontier (interior (K : Set (Euc n))) ↔ ρ y = 1 :=
    polarSupport_eq_one_iff_mem_frontier_interior h0
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      (hg₀_meas.comp ((hρ_cont.measurable.inv).smul measurable_id))
  have hS_open : IsOpen S :=
    (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hρ_cont).inter
      (isOpen_lt hρ_cont (continuous_const (y := (1 : ℝ))))
  have hco := hρ_globLip.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hS_open.measurableSet.nullMeasurableSet hw_meas.aemeasurable
  have hdim_sub : Module.finrank ℝ (Euc n) - Module.finrank ℝ ℝ = n := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self]; omega
  rw [hdim_sub] at hco
  have hfiber (r : ℝ) :
      (∫⁻ y in S ∩ ρ ⁻¹' {r}, w y ∂μHE[n]) =
        (Ioo (1 / 2 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (t ^ n) *
            ∫⁻ x in frontier (interior (K : Set (Euc n))), ENNReal.ofReal (g₀ x) ∂μHE[n]) r := by
    by_cases hr : r ∈ Ioo (1 / 2 : ℝ) 1
    · rw [Set.indicator_of_mem hr]
      have hr_pos : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
      have hset : S ∩ ρ ⁻¹' {r} = r • frontier (interior (K : Set (Euc n))) := by
        ext y; constructor
        · rintro ⟨_, hyr⟩
          have hyr' : ρ y = r := hyr
          refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr_pos.ne' y⟩
          rw [hρ_eq_one_iff,
            hρ_hom y r⁻¹ (inv_nonneg.mpr hr_pos.le), hyr', inv_mul_cancel₀ hr_pos.ne']
        · rintro ⟨x, hx, rfl⟩
          have hx1 : ρ x = 1 := (hρ_eq_one_iff x).mp hx
          have hrx : ρ (r • x) = r := by rw [hρ_hom x r hr_pos.le, hx1, mul_one]
          exact ⟨⟨hrx.symm ▸ hr.1, hrx.symm ▸ hr.2⟩, hrx⟩
      rw [hset, lintegral_smul_euclideanHausdorffMeasure hr_pos hw_meas]
      congr 1
      refine setLIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
      have hx1 : ρ x = 1 := (hρ_eq_one_iff x).mp hx
      dsimp only [w]
      rw [hρ_hom x r hr_pos.le, hx1, mul_one, inv_smul_smul₀ hr_pos.ne']
    · rw [Set.indicator_of_notMem hr]
      have hempty : S ∩ ρ ⁻¹' {r} = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hyS hyr
        exact hr ⟨hyr ▸ hyS.1, hyr ▸ hyS.2⟩
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  calc (∫⁻ y in S, ENNReal.ofReal (fderiv ℝ ρ y).adjoint.normDet * w y)
      = ∫⁻ r : ℝ, ∫⁻ y in S ∩ ρ ⁻¹' {r}, w y ∂μHE[n] := hco
    _ = ∫⁻ r : ℝ, (Ioo (1 / 2 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (t ^ n) *
            ∫⁻ x in frontier (interior (K : Set (Euc n))), ENNReal.ofReal (g₀ x) ∂μHE[n]) r :=
        lintegral_congr hfiber
    _ = _ := by
        rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
        exact MeasureTheory.lintegral_mul_const _
          (show Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ n) from
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const n))

private lemma polarShellMap_fderiv_det_normDet {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    let h := K.innerSupportFun
    let ρ := (K.polarBody h0).innerSupportFun
    let A : Set (Euc n) := {z : Euc n | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
    let Φ : Euc n → Euc n := fun z ↦ ‖z‖ • gradient h z
    let DF : Euc n → Euc n →L[ℝ] Euc n := fun z ↦
      (innerSL ℝ (‖z‖⁻¹ • z)).smulRight (gradient h (‖z‖⁻¹ • z)) +
        fderiv ℝ (gradient h) (‖z‖⁻¹ • z)
    (∀ {z : Euc n}, z ≠ 0 → ρ (Φ z) = ‖z‖) ∧
      (∀ z ∈ A, HasFDerivWithinAt Φ (DF z) A z) ∧
      (∀ {z : Euc n} (hz : z ≠ 0),
        |(DF z).toLinearMap.det| = h (unitDir hz : Euc n) / K.gaussCurvature (unitDir hz)) ∧
      (∀ {z : Euc n} (hz : z ≠ 0),
        (fderiv ℝ ρ (Φ z)).adjoint.normDet = (h (unitDir hz : Euc n))⁻¹) := by
  intro h ρ A Φ DF
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  have hKp : (K.polarBody h0).IsSmoothStrictlyConvex := hK.polarBody hdim h0
  have hK2 : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK.isC2Plus).1
  have hρ2 : ContDiffOn ℝ 2 ρ ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hKp.isC2Plus).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → h (c • z) = c * h z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hρ_hom : ∀ z (c : ℝ), 0 ≤ c → ρ (c • z) = c * ρ z :=
    fun z _ hc ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg z hc
  have hρ_zero : ρ 0 = 0 := innerSupportFun_zero _
  have hρ_grad : ∀ u : Sph n, ρ (gradient h u.1) = 1 := fun u ↦
    polarBody_innerSupportFun_gradient hK h0 u
  have hΦ_ρ : ∀ {z : Euc n}, z ≠ 0 → ρ (Φ z) = ‖z‖ := fun {z} hz ↦ by
    dsimp only [Φ]
    rw [hρ_hom _ ‖z‖ (norm_nonneg z), gradient_innerSupportFun_unit hK.isC2Plus hz,
      hρ_grad (unitDir hz), mul_one]
  refine ⟨@hΦ_ρ, ?_, ?_, ?_⟩
  · intro z hzA
    have hz : z ≠ 0 := fun h0z ↦ by
      have hz' : (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 := hzA
      rw [h0z, norm_zero] at hz'; linarith [hz'.1]
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set u : Euc n := ‖z‖⁻¹ • z
    have hnorm_fd : HasFDerivAt (fun x : Euc n ↦ ‖x‖) (innerSL ℝ u) z := by
      have h1 := (Real.hasDerivAt_sqrt (pow_pos hp 2).ne').comp_hasFDerivAt
        z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
      have hfun : (fun x : Euc n ↦ Real.sqrt (‖x‖ ^ 2)) = fun x : Euc n ↦ ‖x‖ :=
        funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
      change HasFDerivAt (fun x : Euc n ↦ Real.sqrt (‖x‖ ^ 2)) _ z at h1
      rw [hfun, Real.sqrt_sq hp.le] at h1
      convert h1 using 1
      ext v; dsimp only [u]; simp [nsmul_eq_mul]; field_simp [hp.ne']
    have hH_z : fderiv ℝ (gradient h) z = ‖z‖⁻¹ • fderiv ℝ (gradient h) u := by
      conv_lhs => rw [← norm_smul_unitDir hz]
      exact fderiv_gradient_smul_of_pos hK2 hh_hom (sphere_val_ne_zero (unitDir hz)) hp
    have hg_diff := differentiableAt_gradient_of_contDiffOn hK2 hz
    have hfd : HasFDerivAt Φ (DF z) z := by
      convert hnorm_fd.smul hg_diff.hasFDerivAt using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change ⟪u, v⟫_ℝ • gradient h u + fderiv ℝ (gradient h) u v =
        ‖z‖ • fderiv ℝ (gradient h) z v + ⟪u, v⟫_ℝ • gradient h z
      rw [gradient_innerSupportFun_unit hK.isC2Plus hz, hH_z]
      change ⟪u, v⟫_ℝ • gradient h u + fderiv ℝ (gradient h) u v =
        ‖z‖ • (‖z‖⁻¹ • fderiv ℝ (gradient h) u v) + ⟪u, v⟫_ℝ • gradient h u
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_comm]
    exact hfd.hasFDerivWithinAt
  · intro z hz
    let u := unitDir hz
    have hu_ne := sphere_val_ne_zero u
    have hdet := det_smulRight_add_eq_inner_mul_det_orth (norm_eq_of_mem_sphere u)
      (gradient h u.1) (fderiv ℝ (gradient h) u.1) (inner_fderiv_gradient_symm hK2 hu_ne)
      (fderiv_gradient_self hK2 hh_hom hu_ne)
    change |((innerSL ℝ u.1).smulRight (gradient h u.1) + fderiv ℝ (gradient h) u.1).toLinearMap.det| = _
    rw [hdet, ← tangentialHessian_def, real_inner_comm (gradient h u.1) u.1,
      inner_gradient_self_eq hK2 hh_hom hu_ne,
      hK.isC2Plus.det_tangentialHessian_eq_inv_gaussCurvature u, div_eq_mul_inv]
    exact abs_of_pos (mul_pos ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 u)
      (inv_pos.mpr (hK.isC2Plus.gaussCurvature_pos u)))
  · intro z hz
    let u := unitDir hz
    have hΦ_ne : Φ z ≠ 0 := by
      intro h0Φ; have h1 := hΦ_ρ hz; rw [h0Φ, hρ_zero] at h1
      linarith [norm_pos_iff.mpr hz]
    have hgrad_Φ : gradient ρ (Φ z) = (h u.1)⁻¹ • u.1 := by
      dsimp only [Φ]
      rw [gradient_smul_of_pos hρ2 hρ_hom (by
          intro h0g; have h1 := hρ_grad u
          rw [← gradient_innerSupportFun_unit hK.isC2Plus hz] at h1
          rw [h0g, hρ_zero] at h1; norm_num at h1) (norm_pos_iff.mpr hz),
        gradient_innerSupportFun_unit hK.isC2Plus hz,
        gradient_polarSupport_at_gradient hn hK h0 u]
    have hfd_eq : fderiv ℝ ρ (Φ z) = InnerProductSpace.toDual ℝ (Euc n) (gradient ρ (Φ z)) := by
      have hd : DifferentiableAt ℝ ρ (Φ z) :=
        (hρ2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hΦ_ne)).differentiableAt (by simp)
      ext v; rw [toDual_gradient]
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hfd_eq,
      (InnerProductSpace.toDual ℝ (Euc n)).norm_map (gradient ρ (Φ z)), hgrad_Φ, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 u).le),
      norm_eq_of_mem_sphere u, mul_one]

private lemma lintegral_shell_polar_eq_sphere {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {g₀ : Euc n → ℝ} (hg₀_meas : Measurable g₀) :
    let ρ := (K.polarBody h0).innerSupportFun
    let S : Set (Euc n) := {y : Euc n | (1 / 2 : ℝ) < ρ y ∧ ρ y < 1}
    let w : Euc n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g₀ ((ρ y)⁻¹ • y))
    (∫⁻ y in S, ENNReal.ofReal (fderiv ℝ ρ y).adjoint.normDet * w y) =
      (∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ n)) *
        ∫⁻ u : Sph n, ENNReal.ofReal (g₀ (gradient K.innerSupportFun u.1) / K.gaussCurvature u)
          ∂(volume : Measure (Euc n)).toSphere := by
  intro ρ S w
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  let h : Euc n → ℝ := K.innerSupportFun
  have hK2 : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK.isC2Plus).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → h (c • z) = c * h z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hρ_hom : ∀ z (c : ℝ), 0 ≤ c → ρ (c • z) = c * ρ z :=
    fun z _ hc ↦ (K.polarBody h0).innerSupportFun_smul_of_nonneg z hc
  have hρ_pos : ∀ z : Euc n, z ≠ 0 → 0 < ρ z := fun z hz ↦
    ((K.polarBody h0).innerSupportFun_pos_iff (K.zero_mem_interior_polarBody h0)).mpr hz
  have hρ_zero : ρ 0 = 0 := innerSupportFun_zero _
  have hρ_eq_one_iff : ∀ y : Euc n, y ∈ frontier (interior (K : Set (Euc n))) ↔ ρ y = 1 :=
    polarSupport_eq_one_iff_mem_frontier_interior h0
  let A : Set (Euc n) := {z : Euc n | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1}
  have hS_sub : S ⊆ ({0}ᶜ : Set (Euc n)) := fun y hy h0y ↦ by
    have hy' : (1 / 2 : ℝ) < ρ y ∧ ρ y < 1 := hy
    rw [Set.mem_singleton_iff.mp h0y, hρ_zero] at hy'; linarith [hy'.1]
  have hA_open : IsOpen A :=
    (isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_norm).inter
      (isOpen_lt continuous_norm (continuous_const (y := (1 : ℝ))))
  let Φ : Euc n → Euc n := fun z ↦ ‖z‖ • gradient h z
  let DF : Euc n → Euc n →L[ℝ] Euc n := fun z ↦
    (innerSL ℝ (‖z‖⁻¹ • z)).smulRight (gradient h (‖z‖⁻¹ • z)) +
      fderiv ℝ (gradient h) (‖z‖⁻¹ • z)
  obtain ⟨hΦ_ρ, hΦ_deriv, hDF_det, hnormDet_ρ⟩ :
      (∀ {z : Euc n}, z ≠ 0 → ρ (Φ z) = ‖z‖) ∧
      (∀ z ∈ A, HasFDerivWithinAt Φ (DF z) A z) ∧
      (∀ {z : Euc n} (hz : z ≠ 0),
        |(DF z).toLinearMap.det| = h (unitDir hz : Euc n) / K.gaussCurvature (unitDir hz)) ∧
      (∀ {z : Euc n} (hz : z ≠ 0),
        (fderiv ℝ ρ (Φ z)).adjoint.normDet = (h (unitDir hz : Euc n))⁻¹) :=
    polarShellMap_fderiv_det_normDet hn hK h0
  have hΦ_image : Φ '' A = S := by
    ext y; constructor
    · rintro ⟨z, hzA, rfl⟩
      have hz : z ≠ 0 := fun h0z ↦ by
        have hz' : (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 := hzA
        rw [h0z, norm_zero] at hz'; linarith [hz'.1]
      exact ⟨(hΦ_ρ hz).symm ▸ hzA.1, (hΦ_ρ hz).symm ▸ hzA.2⟩
    · intro hyS
      have hy : y ≠ 0 := hS_sub hyS
      have hr_pos : 0 < ρ y := hρ_pos y hy
      have hp_fr : (ρ y)⁻¹ • y ∈ frontier (K : Set (Euc n)) := by
        rw [← frontier_interior_eq_frontier_convexBody h0, hρ_eq_one_iff,
          hρ_hom y (ρ y)⁻¹ (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      rw [hK.isC2Plus.frontier_eq_image_gradient hdim] at hp_fr
      obtain ⟨u, -, hu_eq⟩ := hp_fr
      change gradient h u.1 = (ρ y)⁻¹ • y at hu_eq
      refine ⟨ρ y • u.1, ?_, ?_⟩
      · change (1 / 2 : ℝ) < ‖ρ y • u.1‖ ∧ ‖ρ y • u.1‖ < 1
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one]
        exact hyS
      · dsimp only [Φ]
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u, mul_one,
          gradient_smul_of_pos hK2 hh_hom (sphere_val_ne_zero u) hr_pos, hu_eq,
          smul_inv_smul₀ hr_pos.ne']
  have hΦ_inj : InjOn Φ A := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_ne : z₁ ≠ 0 := fun h0z ↦ by
      have hz' : (1 / 2 : ℝ) < ‖z₁‖ ∧ ‖z₁‖ < 1 := hz₁
      rw [h0z, norm_zero] at hz'; linarith [hz'.1]
    have hz₂_ne : z₂ ≠ 0 := fun h0z ↦ by
      have hz' : (1 / 2 : ℝ) < ‖z₂‖ ∧ ‖z₂‖ < 1 := hz₂
      rw [h0z, norm_zero] at hz'; linarith [hz'.1]
    have hr_eq : ‖z₁‖ = ‖z₂‖ := by rw [← hΦ_ρ hz₁_ne, ← hΦ_ρ hz₂_ne, heq]
    have hr_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁_ne
    have hg_eq : gradient h (unitDir hz₁_ne : Euc n) = gradient h (unitDir hz₂_ne : Euc n) := by
      have h1 : ‖z₁‖ • gradient h (unitDir hz₁_ne : Euc n) =
          ‖z₁‖ • gradient h (unitDir hz₂_ne : Euc n) := by
        dsimp only [Φ] at heq
        rw [← gradient_innerSupportFun_unit hK.isC2Plus hz₁_ne,
          ← gradient_innerSupportFun_unit hK.isC2Plus hz₂_ne, hr_eq]
        exact hr_eq ▸ heq
      exact smul_right_injective (Euc n) hr_pos.ne' h1
    have hu_eq : (unitDir hz₁_ne : Euc n) = (unitDir hz₂_ne : Euc n) :=
      hK.isC2Plus.gradient_injOn_sphere
        (fun u hu ↦ (zero_mem_interior_iff_forall_sphere_pos K).mp h0 ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩)
        (norm_eq_of_mem_sphere (unitDir hz₁_ne)) (norm_eq_of_mem_sphere (unitDir hz₂_ne)) hg_eq
    rw [← norm_smul_unitDir hz₁_ne, ← norm_smul_unitDir hz₂_ne, hr_eq, hu_eq]
  rw [← hΦ_image, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hA_open.measurableSet hΦ_deriv hΦ_inj]
  have hcongr :
      (∫⁻ z in A, ENNReal.ofReal |(DF z).toLinearMap.det| *
          (ENNReal.ofReal (fderiv ℝ ρ (Φ z)).adjoint.normDet * w (Φ z))) =
        ∫⁻ z in A, (if hz : z = 0 then 0 else
          ENNReal.ofReal (g₀ (gradient h (unitDir hz : Euc n)) /
            K.gaussCurvature (unitDir hz))) := by
    refine setLIntegral_congr_fun hA_open.measurableSet fun z hzA ↦ ?_
    have hz : z ≠ 0 := fun h0z ↦ by
      have hz' : (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 1 := hzA
      rw [h0z, norm_zero] at hz'; linarith [hz'.1]
    simp only [hz, ↓reduceDIte]
    have hhu_pos : 0 < h (unitDir hz : Euc n) :=
      (zero_mem_interior_iff_forall_sphere_pos K).mp h0 (unitDir hz)
    have hK_pos : 0 < K.gaussCurvature (unitDir hz) :=
      hK.isC2Plus.gaussCurvature_pos (unitDir hz)
    have hw_val : w (Φ z) = ENNReal.ofReal (g₀ (gradient h (unitDir hz : Euc n))) := by
      dsimp only [w]
      rw [hΦ_ρ hz]
      dsimp only [Φ]
      rw [inv_smul_smul₀ (norm_pos_iff.mpr hz).ne', gradient_innerSupportFun_unit hK.isC2Plus hz]
    rw [hDF_det hz, hnormDet_ρ hz, hw_val, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hhu_pos.le hK_pos.le),
      show (h (unitDir hz : Euc n) / K.gaussCurvature (unitDir hz)) *
          (h (unitDir hz : Euc n))⁻¹ = (K.gaussCurvature (unitDir hz))⁻¹ by
        field_simp [hhu_pos.ne', hK_pos.ne'],
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le), inv_mul_eq_div]
  rw [hcongr]
  have hf_meas : Measurable (fun u : Sph n ↦
      ENNReal.ofReal (g₀ (gradient h u.1) / K.gaussCurvature u)) := by
    have hgrad_c : Continuous (fun u : Sph n ↦ gradient h u.1) :=
      (contDiffOn_gradient_of_contDiffOn (m := 1) hK2).continuousOn.comp_continuous
        continuous_subtypeVal sphere_val_ne_zero
    have hK_c : Continuous (fun u : Sph n ↦ K.gaussCurvature u) :=
      continuous_gaussCurvature hK.isC2Plus
    exact ENNReal.measurable_ofReal.comp ((hg₀_meas.comp hgrad_c.measurable).div hK_c.measurable)
  exact lintegral_shell_homog_zero hf_meas

/-- **Gauss-map surface area formula for smooth strictly convex bodies with `0 ∈ interior K`**:
for `1 ≤ n`, `K.IsSmoothStrictlyConvex`, `0 ∈ interior K`, and any nonnegative function
`g : Euc n → ℝ` continuous on `frontier K`,
`∫ x in frontier (interior K), g x ∂μHE[n] = ∫ u : S^n, g (∇h_K(u)) / K.gaussCurvature u ∂σ`. -/
theorem setIntegral_frontier_eq_integral_toSphere_div_gaussCurvature {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    {g : Euc n → ℝ} (hg_cont : ContinuousOn g (frontier (K : Set (Euc n))))
    (hg_nn : ∀ x ∈ frontier (K : Set (Euc n)), 0 ≤ g x) :
    ∫ x in frontier (interior (K : Set (Euc n))), g x ∂μHE[n] =
      ∫ u : Sph n, g (gradient K.innerSupportFun u.1) / K.gaussCurvature u
        ∂(volume : Measure (Euc n)).toSphere := by
  let Ω : Set (Euc n) := interior (K : Set (Euc n))
  let h : Euc n → ℝ := K.innerSupportFun
  have hK2 : ContDiffOn ℝ 2 h ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK.isC2Plus).1
  let g₀ : Euc n → ℝ := (frontier (K : Set (Euc n))).indicator g
  have hg₀_meas : Measurable g₀ := by
    intro t ht
    have hpre : g₀ ⁻¹' t = (Subtype.val '' ((frontier (K : Set (Euc n))).domRestrict g ⁻¹' t)) ∪
        ((frontier (K : Set (Euc n)))ᶜ ∩ {x : Euc n | (0 : ℝ) ∈ t}) := by
      ext x; simp only [g₀, Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases hx : x ∈ frontier (K : Set (Euc n))
      · rw [Set.indicator_of_mem hx]; simp [hx]
      · rw [Set.indicator_of_notMem hx]; simp [hx]
    rw [hpre]
    refine ((MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hg_cont).measurable ht)).union
      (isClosed_frontier.measurableSet.compl.inter ?_)
    by_cases h0t : (0 : ℝ) ∈ t <;> simp [h0t]
  have hg₀_eq : ∀ x ∈ frontier (K : Set (Euc n)), g₀ x = g x := fun x hx ↦
    Set.indicator_of_mem hx g
  have hway1 := lintegral_shell_polar_eq_coarea h0 hg₀_meas
  have hway2 := lintegral_shell_polar_eq_sphere hn hK h0 hg₀_meas
  -- Cancel the positive finite shell factor `C = ∫⁻ r in Ioo (1/2) 1, ofReal (r^n)`
  let C : ℝ≥0∞ := ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (r ^ n)
  have hC_ne_zero : C ≠ 0 := by
    have hle : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (Ioo (1 / 2 : ℝ) 1) ≤ C := by
      rw [← MeasureTheory.setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le n)
    have hpos : 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (Ioo (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact (lt_of_lt_of_le hpos hle).ne'
  have hC_ne_top : C ≠ ⊤ := by
    have hle : C ≤ ENNReal.ofReal 1 * volume (Ioo (1 / 2 : ℝ) 1) := by
      rw [← MeasureTheory.setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦
        ENNReal.ofReal_le_ofReal (pow_le_one₀ (by linarith [hr.1]) hr.2.le)
    have hlt : ENNReal.ofReal 1 * volume (Ioo (1 / 2 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt hle hlt).ne
  have hl_eq :
      (∫⁻ x in frontier Ω, ENNReal.ofReal (g₀ x) ∂μHE[n]) =
        ∫⁻ u : Sph n, ENNReal.ofReal (g₀ (gradient h u.1) / K.gaussCurvature u)
          ∂(volume : Measure (Euc n)).toSphere :=
    (ENNReal.mul_right_inj hC_ne_zero hC_ne_top).mp (hway1.symm.trans hway2)
  -- Convert `ℝ≥0∞` lintegral equality to `ℝ` Bochner integral equality
  have hfr_eq : frontier Ω = frontier (K : Set (Euc n)) :=
    frontier_interior_eq_frontier_convexBody h0
  have hL_real :
      (∫ x in frontier Ω, g x ∂μHE[n]) =
        (∫⁻ x in frontier Ω, ENNReal.ofReal (g₀ x) ∂μHE[n]).toReal := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦ hg_nn x (hfr_eq ▸ hx))
      ((hg_cont.mono hfr_eq.le).aestronglyMeasurable isClosed_frontier.measurableSet)]
    congr 1
    exact setLIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
      rw [hg₀_eq x (hfr_eq ▸ hx)]
  have hR_real :
      (∫ u : Sph n, g (gradient h u.1) / K.gaussCurvature u ∂(volume : Measure (Euc n)).toSphere) =
        (∫⁻ u : Sph n, ENNReal.ofReal (g₀ (gradient h u.1) / K.gaussCurvature u)
          ∂(volume : Measure (Euc n)).toSphere).toReal := by
    have hgrad_c : Continuous (fun u : Sph n ↦ gradient h u.1) :=
      (contDiffOn_gradient_of_contDiffOn (m := 1) hK2).continuousOn.comp_continuous
        continuous_subtypeVal sphere_val_ne_zero
    have hK_c : Continuous (fun u : Sph n ↦ K.gaussCurvature u) :=
      continuous_gaussCurvature hK.isC2Plus
    have hg_sph_c : Continuous (fun u : Sph n ↦ g (gradient h u.1) / K.gaussCurvature u) :=
      (hg_cont.comp_continuous hgrad_c fun u ↦
        hK.isC2Plus.gradient_innerSupportFun_mem_frontier u).div hK_c
        fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne'
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun u ↦ div_nonneg
        (hg_nn _ (hK.isC2Plus.gradient_innerSupportFun_mem_frontier u))
        (hK.isC2Plus.gaussCurvature_pos u).le)
      hg_sph_c.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun u ↦ by
      rw [hg₀_eq _ (hK.isC2Plus.gradient_innerSupportFun_mem_frontier u)]
  rw [hL_real, hl_eq, ← hR_real]

end GaussMapAreaFormula

/-! ### Section 3: Lemma 3.2 (`\label{HK reformulation}`) with NO sign assumption on `h` -/

section Lemma32

private lemma heintzeKarcher_laplaceBeltrami_nonneg_of_zero_mem_interior {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n))) :
    0 ≤ ∫ u : Sph n,
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
        K.gaussCurvature u
      ∂(volume : Measure (Euc n)).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let Ω : Set (Euc n) := interior (K : Set (Euc n))
  let ρ := (K.polarBody h0).innerSupportFun
  let ν : Euc n → Euc n := fun y ↦ ‖gradient ρ y‖⁻¹ • gradient ρ y
  let H : Euc n → ℝ := fun y ↦
    (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ ν y (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ))) -
      inner ℝ (fderiv ℝ ν y (ν y)) (ν y)
  have hΩ := isC2BoundedOpen_interior_of_isSmoothStrictlyConvex hn hK h0
  obtain ⟨hH, _, hH_pos_u, hAMHM, hH_pos_fr, hH_cont⟩ :=
    exists_hasMeanCurvature_interior_convexBody hn hK h0
  have hHK := HypersurfaceRigidity.heintzeKarcher_inequality hn hΩ hH hH_pos_fr
  -- Rewrite `heintzeKarcherIntegral` via the Gauss-map surface area formula
  have hfr_eq : frontier Ω = frontier (K : Set (Euc n)) :=
    frontier_interior_eq_frontier_convexBody h0
  have hg_cont : ContinuousOn (fun x : Euc n ↦ (n : ℝ) / H x) (frontier (K : Set (Euc n))) :=
    continuousOn_const.div (hfr_eq ▸ hH_cont) fun x hx ↦ (hH_pos_fr x (hfr_eq.symm ▸ hx)).ne'
  have hg_nn : ∀ x ∈ frontier (K : Set (Euc n)), 0 ≤ (n : ℝ) / H x := fun x hx ↦
    div_nonneg (Nat.cast_nonneg n) (hH_pos_fr x (hfr_eq.symm ▸ hx)).le
  have harea := setIntegral_frontier_eq_integral_toSphere_div_gaussCurvature hn hK h0 hg_cont hg_nn
  -- Rewrite `euclideanVolume n Ω` via `IsC2Plus.volume_real_eq_integral`
  have hvol_eq : euclideanVolume n Ω =
      (1 / ((n : ℝ) + 1)) * ∫ u : Sph n, K.innerSupportFun u.1 / K.gaussCurvature u ∂σ := by
    have hvol_K : volume Ω = volume (K : Set (Euc n)) := by
      have hdiff : volume ((K : Set (Euc n)) \ Ω) = 0 :=
        measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure)
          (K.convex.addHaar_frontier volume)
      exact measure_congr (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr interior_subset, measure_empty],
        hdiff⟩)
    rw [euclideanVolume_def, hvol_K]
    have hv := hK.isC2Plus.volume_real_eq_integral (Nat.le_add_left 1 n)
    rw [Measure.real, Nat.cast_add, Nat.cast_one] at hv
    rw [hv]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hK.isC2Plus.det_tangentialHessian_eq_inv_gaussCurvature u, div_eq_mul_inv]
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK.isC2Plus).1
  have hu2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (K.innerSupportFun ∘ Subtype.val) :=
    contMDiff_comp_coe_sphere_of_contDiffOn hK2
  have hK_cont : Continuous (fun u : Sph n ↦ K.gaussCurvature u) :=
    continuous_gaussCurvature hK.isC2Plus
  have hgrad_cont : Continuous (fun u : Sph n ↦ gradient K.innerSupportFun u.1) :=
    (contDiffOn_gradient_of_contDiffOn (m := 1) hK2).continuousOn.comp_continuous
      continuous_subtypeVal sphere_val_ne_zero
  -- Combine `n * ((n + 1) * |Ω|) ≤ n * ∫ (n / H) / K ≤ ∫ (Δ̄h + n h) / K`
  have hstep1 :
      (n : ℝ) * (∫ u : Sph n, K.innerSupportFun u.1 / K.gaussCurvature u ∂σ) ≤
        (n : ℝ) * (∫ u : Sph n,
          ((n : ℝ) / H (gradient K.innerSupportFun u.1)) / K.gaussCurvature u ∂σ) := by
    have h1 : ((n : ℝ) + 1) * euclideanVolume n Ω =
        ∫ u : Sph n, K.innerSupportFun u.1 / K.gaussCurvature u ∂σ := by
      rw [hvol_eq]; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]
    rw [h1] at hHK
    change _ ≤ ∫ x in frontier Ω, (n : ℝ) / H x ∂μHE[n] at hHK
    rw [harea] at hHK
    exact mul_le_mul_of_nonneg_left hHK (Nat.cast_nonneg n)
  have hstep2 :
      (n : ℝ) * (∫ u : Sph n,
          ((n : ℝ) / H (gradient K.innerSupportFun u.1)) / K.gaussCurvature u ∂σ) ≤
        ∫ u : Sph n, (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u +
          (n : ℝ) * K.innerSupportFun u.1) / K.gaussCurvature u ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono
      (integrable_of_continuous_toSphere (continuous_const.mul
        ((hg_cont.comp_continuous hgrad_cont fun u ↦
          hK.isC2Plus.gradient_innerSupportFun_mem_frontier u).div hK_cont
          fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne')))
      (integrable_of_continuous_toSphere
        (((continuous_laplaceBeltrami hu2).add
          (continuous_const.mul hu2.continuous)).div hK_cont
          fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne'))
      fun u ↦ ?_
    have hσ1 : LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) =
        TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u +
          (n : ℝ) * K.innerSupportFun u.1 := by
      have h1 := elemSymmSupport_one_eq_laplaceBeltrami_add hu2 u
      rwa [elemSymmSupport, supportHessian_innerSupportFun] at h1
    have hle_num : (n : ℝ) * ((n : ℝ) / H (gradient K.innerSupportFun u.1)) ≤
        TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u +
          (n : ℝ) * K.innerSupportFun u.1 := by
      rw [← hσ1, mul_div_assoc', ← sq, div_le_iff₀ (hH_pos_u u)]
      exact hAMHM u
    have hKpos := hK.isC2Plus.gaussCurvature_pos u
    calc (n : ℝ) * (((n : ℝ) / H (gradient K.innerSupportFun u.1)) / K.gaussCurvature u)
        = ((n : ℝ) * ((n : ℝ) / H (gradient K.innerSupportFun u.1))) / K.gaussCurvature u := by
          ring
      _ ≤ _ := div_le_div_of_nonneg_right hle_num hKpos.le
  have hsplit :
      (∫ u : Sph n, (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u +
          (n : ℝ) * K.innerSupportFun u.1) / K.gaussCurvature u ∂σ) =
        (∫ u : Sph n, TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
          K.gaussCurvature u ∂σ) +
        (n : ℝ) * ∫ u : Sph n, K.innerSupportFun u.1 / K.gaussCurvature u ∂σ := by
    have ha : Integrable (fun u : Sph n ↦
        TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
          K.gaussCurvature u) σ :=
      integrable_of_continuous_toSphere
        ((continuous_laplaceBeltrami hu2).div hK_cont fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne')
    have hb : Integrable (fun u : Sph n ↦
        ((n : ℝ) * K.innerSupportFun u.1) / K.gaussCurvature u) σ :=
      integrable_of_continuous_toSphere
        ((continuous_const.mul hu2.continuous).div hK_cont
          fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne')
    have hadd : (fun u : Sph n ↦
        (TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u +
          (n : ℝ) * K.innerSupportFun u.1) / K.gaussCurvature u) =
        fun u : Sph n ↦
          TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
            K.gaussCurvature u +
          ((n : ℝ) * K.innerSupportFun u.1) / K.gaussCurvature u :=
      funext fun _ ↦ add_div _ _ _
    rw [hadd, integral_add ha hb, ← integral_const_mul]
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  linarith

/-- **Lemma 3.2 (`\label{HK reformulation}`, NO sign assumption on `h`)**:
for `1 ≤ n` and ANY smooth strictly convex body `K` in `ℝ^{n+1}` (with no assumption that
`0 ∈ interior K` or `h > 0`),
$$\int_{\mathbb{S}^n} \frac{\bar{\Delta} h}{\mathcal{K}} \, d\mu \ge 0.$$ -/
theorem heintzeKarcher_laplaceBeltrami_nonneg {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex) :
    0 ≤ ∫ u : Sph n,
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
        K.gaussCurvature u
      ∂(volume : Measure (Euc n)).toSphere := by
  have hdim : 2 ≤ Module.finrank ℝ (Euc n) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨p₀, hp₀⟩ := hK.isC2Plus.interior_nonempty hdim
  let K' : ConvexBody (Euc n) := (-p₀) +ᵥ K
  have hK' : K'.IsSmoothStrictlyConvex := hK.vadd (-p₀)
  have h0' : (0 : Euc n) ∈ interior (K' : Set (Euc n)) := by
    have hv : interior (K' : Set (Euc n)) = (-p₀) +ᵥ interior (K : Set (Euc n)) := by
      rw [coe_vadd]
      have h1 := (Homeomorph.addLeft (-p₀)).image_interior (K : Set (Euc n))
      have hset : ∀ s : Set (Euc n), (-p₀) +ᵥ s = (Homeomorph.addLeft (-p₀)) '' s := fun _ ↦ rfl
      rw [hset, hset, h1]
    rw [hv]
    exact ⟨p₀, hp₀, by simp⟩
  have hbase := heintzeKarcher_laplaceBeltrami_nonneg_of_zero_mem_interior hn hK' h0'
  -- Compare `K'` and `K`: same Gauss curvature, and `Δ̄ h_{K'} = Δ̄ h_K + n ⟨p₀, u⟩`
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK.isC2Plus).1
  have hu2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (K.innerSupportFun ∘ Subtype.val) :=
    contMDiff_comp_coe_sphere_of_contDiffOn hK2
  have hsupp' : (K'.innerSupportFun ∘ Subtype.val) =
      fun u : Sph n ↦ K.innerSupportFun u.1 + ⟪-p₀, u.1⟫_ℝ := funext fun u ↦ by
    change ((-p₀) +ᵥ K).innerSupportFun u.1 = _
    rw [innerSupportFun_vadd, add_comm]
  have hhess' (u : Sph n) :
      tangentialHessian K'.innerSupportFun u.1 = tangentialHessian K.innerSupportFun u.1 := by
    have heq : K'.innerSupportFun = fun z : Euc n ↦ ⟪-p₀, z⟫_ℝ + K.innerSupportFun z :=
      funext fun z ↦ innerSupportFun_vadd (-p₀) K z
    have hlin_c2 : ContDiffOn ℝ 2 (fun z : Euc n ↦ ⟪-p₀, z⟫_ℝ) ({0}ᶜ : Set (Euc n)) :=
      (innerSL ℝ (-p₀)).contDiff.contDiffOn
    have hlin_zero : tangentialHessian (fun z : Euc n ↦ ⟪-p₀, z⟫_ℝ) u.1 = 0 := by
      ext w
      have hg : gradient (fun z : Euc n ↦ ⟪-p₀, z⟫_ℝ) = fun _ : Euc n ↦ -p₀ := by
        funext z; exact (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ (-p₀)).hasFDerivAt).gradient
      rw [tangentialHessian_apply, hg, fderiv_const_apply]; simp
    rw [heq, tangentialHessian_add_of_contDiffOn hlin_c2 hK2 (sphere_val_ne_zero u), hlin_zero,
      zero_add]
  have hgauss' (u : Sph n) : K'.gaussCurvature u = K.gaussCurvature u := by
    have h1 := hK'.isC2Plus.det_tangentialHessian_eq_inv_gaussCurvature u
    have h2 := hK.isC2Plus.det_tangentialHessian_eq_inv_gaussCurvature u
    rw [hhess' u, h2] at h1
    exact inv_injective h1.symm
  have hlap' (u : Sph n) :
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K'.innerSupportFun ∘ Subtype.val) u =
        TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u +
          (n : ℝ) * ⟪p₀, u.1⟫_ℝ := by
    have hlin_c2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun x : Sph n ↦ ⟪-p₀, x.1⟫_ℝ) :=
      contMDiff_comp_coe_sphere_of_contDiffOn (innerSL ℝ (-p₀)).contDiff.contDiffOn
    have h1 := elemSymmSupport_one_eq_laplaceBeltrami_add (hu2.add hlin_c2) u
    have h2 := elemSymmSupport_one_eq_laplaceBeltrami_add hu2 u
    have hadd_eq : (K.innerSupportFun ∘ Subtype.val + fun x : Sph n ↦ ⟪-p₀, x.1⟫_ℝ) =
        (K'.innerSupportFun ∘ Subtype.val) := hsupp'.symm
    rw [hadd_eq] at h1
    have hsh : supportHessian (K'.innerSupportFun ∘ Subtype.val) u =
        supportHessian (K.innerSupportFun ∘ Subtype.val) u := by
      rw [supportHessian_innerSupportFun, supportHessian_innerSupportFun, hhess' u]
    rw [elemSymmSupport, hsh, ← elemSymmSupport, h2] at h1
    have hval : (K'.innerSupportFun ∘ Subtype.val) u = K.innerSupportFun u.1 - ⟪p₀, u.1⟫_ℝ := by
      change ((-p₀) +ᵥ K).innerSupportFun u.1 = _
      rw [innerSupportFun_vadd, inner_neg_left]; ring
    rw [hval] at h1
    simp only [Function.comp_apply] at h1
    linarith
  have hK_cont : Continuous (fun u : Sph n ↦ K.gaussCurvature u) :=
    continuous_gaussCurvature hK.isC2Plus
  have hzero_lin :
      ∫ u : Sph n, ⟪p₀, u.1⟫_ℝ / K.gaussCurvature u ∂(volume : Measure (Euc n)).toSphere = 0 := by
    have hrew : (fun u : Sph n ↦ ⟪p₀, u.1⟫_ℝ / K.gaussCurvature u) =
        fun u : Sph n ↦ ⟪p₀, u.1⟫_ℝ *
          LinearMap.elemSymm n (tangentialHessian K.innerSupportFun u.1) := funext fun u ↦ by
      rw [elemSymm_eq_det_of_finrank (finrank_orth_sphere_succ n u),
        hK.isC2Plus.det_tangentialHessian_eq_inv_gaussCurvature u, div_eq_mul_inv]
    rw [hrew]
    exact integral_inner_mul_elemSymm_tangentialHessian_eq_zero (Nat.le_add_left 1 n) n
      hK.isC2Plus p₀
  have hsplit :
      (∫ u : Sph n,
          TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K'.innerSupportFun ∘ Subtype.val) u /
            K'.gaussCurvature u ∂(volume : Measure (Euc n)).toSphere) =
        (∫ u : Sph n,
          TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
            K.gaussCurvature u ∂(volume : Measure (Euc n)).toSphere) +
        (n : ℝ) * ∫ u : Sph n, ⟪p₀, u.1⟫_ℝ / K.gaussCurvature u
          ∂(volume : Measure (Euc n)).toSphere := by
    have ha : Integrable (fun u : Sph n ↦
        TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
          K.gaussCurvature u) (volume : Measure (Euc n)).toSphere :=
      integrable_of_continuous_toSphere
        ((continuous_laplaceBeltrami hu2).div hK_cont fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne')
    have hb : Integrable (fun u : Sph n ↦
        (n : ℝ) * (⟪p₀, u.1⟫_ℝ / K.gaussCurvature u)) (volume : Measure (Euc n)).toSphere :=
      integrable_of_continuous_toSphere (continuous_const.mul
        (((innerSL ℝ p₀).continuous.comp continuous_subtypeVal).div hK_cont
          fun u ↦ (hK.isC2Plus.gaussCurvature_pos u).ne'))
    rw [← integral_const_mul, ← integral_add ha hb]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hlap' u, hgauss' u, add_div, mul_div_assoc]
  rw [hsplit, hzero_lin, mul_zero, add_zero] at hbase
  exact hbase

end Lemma32

end NonHomogeneousCurvature
