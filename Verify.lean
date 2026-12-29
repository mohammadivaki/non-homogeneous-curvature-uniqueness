/-
  Verification and axiom audit for `NonHomogeneousCurvature`.
  Checks:
  1. Every declaration (including private/auxiliary ones) in every `NonHomogeneousCurvature.*`
     module depends ONLY on the three standard Lean axioms (`propext`, `Classical.choice`,
     `Quot.sound`), with zero `sorryAx` and zero custom/PaperLib axioms.
  2. Independent type-signature checks for every main theorem, lemma, and corollary from
     arXiv:2307.06252.
-/
import Lean
import NonHomogeneousCurvature

open Lean Elab Command
open NonHomogeneousCurvature
open _root_.ConvexBody Manifold MeasureTheory Metric Set
open scoped ContDiff Gradient Manifold

section AxiomAudit

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let header := env.header
  let mut projectModIdxs : Array Nat := #[]
  for i in [:header.moduleNames.size] do
    let m := header.moduleNames[i]!
    if m == `NonHomogeneousCurvature || m.getRoot == `NonHomogeneousCurvature then
      projectModIdxs := projectModIdxs.push i
  if projectModIdxs.isEmpty then
    throwError "No NonHomogeneousCurvature modules found in environment!"
  let mut checkedCount : Nat := 0
  let mut badDecls : Array (Name × List Name) := #[]
  let mut axiomDecls : Array Name := #[]
  for (name, cinfo) in env.constants.map₁ do
    match env.getModuleIdxFor? name with
    | some idx =>
      if projectModIdxs.contains idx.toNat then
        if cinfo.isUnsafe then continue
        match cinfo with
        | .axiomInfo _ => axiomDecls := axiomDecls.push name
        | _ =>
          let axioms ← Lean.collectAxioms name
          let bad := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
          checkedCount := checkedCount + 1
          if !bad.isEmpty then
            badDecls := badDecls.push (name, bad)
    | none => pure ()
  if !axiomDecls.isEmpty then
    throwError s!"Custom axioms declared in NonHomogeneousCurvature: {axiomDecls.toList}"
  if !badDecls.isEmpty then
    throwError s!"Declarations using non-standard axioms: {badDecls.toList}"
  IO.println s!"[AUDIT PASS] Checked {checkedCount} declarations across {projectModIdxs.size} modules: ONLY standard axioms (propext, Classical.choice, Quot.sound)."
  let mainTheorems : List Name := [
    ``NonHomogeneousCurvature.magic_sigma_k_ineq_cleared_of_isC2Plus,
    ``NonHomogeneousCurvature.magic_sigma_k_ineq_cleared_convex,
    ``NonHomogeneousCurvature.magic_sigma_k_ineq_convex,
    ``NonHomogeneousCurvature.magic_sigma_k_ineq_even_convex,
    ``NonHomogeneousCurvature.sigma_k_soliton_const,
    ``NonHomogeneousCurvature.theorem_1_1_sigma_k_soliton,
    ``NonHomogeneousCurvature.firey_kinematic_uniqueness,
    ``NonHomogeneousCurvature.firey_kinematic_uniqueness_convexBody,
    ``NonHomogeneousCurvature.theorem_1_1_unit_sphere_witness,
    ``NonHomogeneousCurvature.setIntegral_frontier_eq_integral_toSphere_div_gaussCurvature,
    ``NonHomogeneousCurvature.heintzeKarcher_laplaceBeltrami_nonneg,
    ``NonHomogeneousCurvature.theorem_1_2_gauss_uniqueness,
    ``NonHomogeneousCurvature.theorem_1_2_gauss_uniqueness_no_sign,
    ``NonHomogeneousCurvature.orlicz_minkowski_uniqueness,
    ``NonHomogeneousCurvature.corollary_1_3_lp_gaussian_minkowski_gt_one,
    ``NonHomogeneousCurvature.corollary_1_3_lp_gaussian_minkowski_eq_one,
    ``NonHomogeneousCurvature.corollary_1_3_lp_gaussian_minkowski,
    ``NonHomogeneousCurvature.corollary_1_3_unit_ball_witness
  ]
  for thm in mainTheorems do
    let axioms ← Lean.collectAxioms thm
    let bad := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
    if !bad.isEmpty then
      throwError s!"Main theorem {thm} uses disallowed axioms: {bad}"
    IO.println s!"  {thm} : {axioms.toList}"

end AxiomAudit

section IndependentSignatureChecks

-- Lemma 3.1 (`\label{magic sigma k ineq}`): convex C² case
example {n k : ℕ} (hkn : k ≤ n) {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (hpos : ∀ x : Sph n, 0 < u x)
    (hdenom : 0 < ∫ x : Sph n, u x * elemSymmSupport k u x ∂(volume : Measure (Euc n)).toSphere) :
    (k : ℝ) * ∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x)
        ∂(volume : Measure (Euc n)).toSphere ≤
      (∫ x : Sph n, u x ^ 2 *
          (elemSymmSupport 1 u x * elemSymmSupport k u x -
            ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x)
          ∂(volume : Measure (Euc n)).toSphere) +
        (k : ℝ) * ‖∫ x : Sph n, (u x * elemSymmSupport k u x) • euclidGrad u x
            ∂(volume : Measure (Euc n)).toSphere‖ ^ 2 /
          ∫ x : Sph n, u x * elemSymmSupport k u x ∂(volume : Measure (Euc n)).toSphere :=
  magic_sigma_k_ineq_convex hkn hu hconv hpos hdenom

-- Theorem 1.1 (`\label{sigma k soliton}`)
example {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y)
    {α : Fin (n + 1) → ℝ}
    (hα_nn : ∀ k : Fin (n + 1), 0 ≤ α k)
    (hα_two : ∃ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ ∧ 0 < α k₁ ∧ 0 < α k₂)
    (hφ₁ : ∀ x y : ℝ, 0 < x → 0 < y →
      let _ : DecidablePred fun k : ℕ ↦ ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩ :=
        Classical.decPred fun k : ℕ ↦ ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩
      let ℓ := Nat.find (show ∃ k : ℕ, ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩ from
        let ⟨k₁, _, _, hk₁, _⟩ := hα_two; ⟨k₁.1, k₁.2, hk₁⟩)
      0 < (ℓ : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x)
    (hφ₂ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y)
    {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (heven : IsEvenOnSphere u) (hpos : ∀ x : Sph n, 0 < u x)
    (heq : ∀ x : Sph n,
      (∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x) = φ (u x) ‖euclidGrad u x‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Sph n, u x = c :=
  theorem_1_1_sigma_k_soliton hφ_c1 hφ_pos hα_nn hα_two hφ₁ hφ₂ hu hconv heven hpos heq

-- Firey's (1974) kinematic measure uniqueness corollary (even isotropic case)
example {n : ℕ} (hn : 1 ≤ n) {α : Fin (n + 1) → ℝ}
    (hα_nn : ∀ k : Fin (n + 1), 0 ≤ α k) (hα0 : α 0 = 0)
    {c : ℝ} (hc : 0 < c)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (hsym : K.IsOriginSymmetric)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (heq : ∀ x : Sph n,
      ∑ k : Fin (n + 1), α k * LinearMap.elemSymm k.1 (tangentialHessian K.innerSupportFun x.1) = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r :=
  firey_kinematic_uniqueness_convexBody hn hα_nn hα0 hc hK hsym h0 heq

-- Lemma 3.2 (`\label{HK reformulation}`, NO sign assumption on `h`)
example {n : ℕ} (hn : 1 ≤ n) {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex) :
    0 ≤ ∫ u : Sph n,
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) (K.innerSupportFun ∘ Subtype.val) u /
        K.gaussCurvature u
      ∂(volume : Measure (Euc n)).toSphere :=
  heintzeKarcher_laplaceBeltrami_nonneg hn hK

-- Theorem 1.2 (`\label{Gauss1}`, positive support function)
example {n : ℕ} (hn : 1 ≤ n) {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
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
        frontier (K : Set (Euc n)) = Metric.sphere 0 r :=
  theorem_1_2_gauss_uniqueness hn hK hh_pos hφ_c1 hφ_d1 hφ_d2 hφ_strict heq

-- Theorem 1.2 (`\label{Gauss1}`, "Moreover" sign-free case `∂₁φ = 0`, `0 ∉ ∂K`, `φ` on `ℝ × (0, ∞)`)
example {n : ℕ} (hn : 1 ≤ n) {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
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
        frontier (K : Set (Euc n)) = Metric.sphere 0 r :=
  theorem_1_2_gauss_uniqueness_no_sign hn hK h0_fr hφ_c1 hφ_d1_zero hφ_d2_pos heq

-- Corollary 1.3 (`\label{lp gaussian}`, unified `p ≥ 1`, no sign assumption for `p = 1`)
example {n : ℕ} (hn : 1 ≤ n) {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (hh_pos : 1 < p → ∀ x : Sph n, 0 < K.innerSupportFun x.1)
    (heq : ∀ x : Sph n,
      (K.innerSupportFun x.1) ^ (p - 1) *
        Real.exp ((1 / 2 : ℝ) * ‖gradient K.innerSupportFun x.1‖ ^ 2) *
        K.gaussCurvature x = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r :=
  corollary_1_3_lp_gaussian_minkowski hn hp hc hK hh_pos heq

-- Isotropic Orlicz-Minkowski uniqueness
example {n : ℕ} (hn : 1 ≤ n) {K : ConvexBody (Euc n)} (hK : K.IsSmoothStrictlyConvex)
    (hh_pos : ∀ x : Sph n, 0 < K.innerSupportFun x.1)
    {ψ : ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ (Ioi 0))
    (hψ_deriv_pos : ∀ x : ℝ, 0 < x → 0 < deriv ψ x)
    (heq : ∀ x : Sph n, ψ (K.innerSupportFun x.1) * K.gaussCurvature x = 1) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r :=
  orlicz_minkowski_uniqueness hn hK hh_pos hψ_c1 hψ_deriv_pos heq

end IndependentSignatureChecks
