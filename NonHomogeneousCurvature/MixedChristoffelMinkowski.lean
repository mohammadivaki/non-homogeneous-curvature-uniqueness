/-
  Theorem 1.1 (`\label{sigma k soliton}`): Uniqueness of positive even convex `C²` solutions
  to mixed Christoffel-Minkowski curvature equations
      ∑_k α_k u σ_k = φ(u, |Du|)
  on `S^n`, together with Firey's (1974) kinematic measure uniqueness corollary and a concrete
  nontrivial positive witness on `S²`.
-/
import NonHomogeneousCurvature.MagicInequality

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

namespace NonHomogeneousCurvature

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Private helpers -/

section Helpers

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  exact h.2

private lemma mgradient_mul_pos {n : ℕ} {f g : Sph n → ℝ} {x : Sph n}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) g x)
    (hfx : 0 < f x) (hgx : 0 < g x) :
    TauCeti.Manifold.mgradient (𝓡 n) (fun y : Sph n ↦ f y * g y) x =
      g x • TauCeti.Manifold.mgradient (𝓡 n) f x +
        f x • TauCeti.Manifold.mgradient (𝓡 n) g x := by
  have hmul_cd : ContDiffOn ℝ 1 (Function.uncurry (fun a b : ℝ ↦ a * b)) (Ioi 0 ×ˢ Ioi 0) :=
    (contDiff_fst.mul contDiff_snd).contDiffOn
  have h := mgradient_comp₂ hmul_cd hf hg hfx hgx
  have hd1 : deriv (fun t : ℝ ↦ t * g x) (f x) = g x := by
    simp
  have hd2 : deriv (fun t : ℝ ↦ f x * t) (g x) = f x := by
    simp
  simpa only [hd1, hd2] using h

private lemma sphere_zero_eq_or_neg (x : Sph 0) : x = northPole 0 ∨ x = -northPole 0 := by
  have hnorm : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hsq : x.1 0 ^ 2 = 1 := by
    have h1 : ‖x.1‖ ^ 2 = ∑ i : Fin 1, ‖x.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq x.1
    rw [hnorm, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  have hnp : (northPole 0).1 0 = 1 := by
    simp [northPole, EuclideanSpace.basisFun_apply]
  rcases sq_eq_one_iff.mp hsq with hx1 | hxm1
  · left; ext i; fin_cases i
    change x.1 0 = (northPole 0).1 0
    rw [hx1, hnp]
  · right; ext i; fin_cases i
    change x.1 0 = -((northPole 0).1 0)
    rw [hxm1, hnp]

end Helpers

/-! ### Theorem 1.1: Uniqueness for mixed `σ_k` curvature equations -/

section MainTheorem

/-- **Theorem 1.1 (`\label{sigma k soliton}`, general form)**:
Let `φ : (0, ∞)² → (0, ∞)` be `C¹`, `α : Fin (n + 1) → ℝ` be nonnegative, and `ℓ : ℕ` satisfy
`∀ k, 0 < α k → ℓ ≤ k`. Suppose `0 < u ∈ C²(S^n)` is even and convex (`A[u] ≥ 0`), and solves
$$\sum_{k=0}^n \alpha_k u \sigma_k(A[u]) = \varphi(u, |Du|) \quad \text{on } \mathbb{S}^n.$$
If $\ell - 1 + x \partial_1(\log \varphi)(x, y) > 0$ and $\partial_2 \varphi(x, y) \ge 0$ on
$(0, \infty)^2$, then `u` is a positive constant on `S^n`. -/
theorem sigma_k_soliton_const {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y)
    {α : Fin (n + 1) → ℝ} (hα_nn : ∀ k : Fin (n + 1), 0 ≤ α k)
    {ℓ : ℕ} (hℓ_le : ∀ k : Fin (n + 1), 0 < α k → ℓ ≤ k.1)
    (hφ₁ : ∀ x y : ℝ, 0 < x → 0 < y →
      0 < (ℓ : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x)
    (hφ₂ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (heven : IsEvenOnSphere u) (hpos : ∀ x : Sph n, 0 < u x)
    (heq : ∀ x : Sph n, ∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x =
      φ (u x) ‖euclidGrad u x‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Sph n, u x = c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨u (northPole 0), hpos (northPole 0), fun x ↦ ?_⟩
    rcases sphere_zero_eq_or_neg x with rfl | rfl
    · rfl
    · exact heven (northPole 0)
  · let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
    let g : Sph n → ℝ := fun x ↦ ‖euclidGrad u x‖
    let ψ : Sph n → ℝ := fun x ↦ φ (u x) (g x)
    have hg_pos (x : Sph n) : 0 < g x := norm_euclidGrad_pos_of_pos hu (hpos x)
    have hψ_pos (x : Sph n) : 0 < ψ x := hφ_pos (u x) (g x) (hpos x) (hg_pos x)
    have hu_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u := hu.of_le one_le_two
    have hg_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 g := contMDiff_norm_euclidGrad hu hg_pos
    have hψ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 ψ := contMDiff_comp₂ hφ_c1 hu_c1 hg_c1 hpos hg_pos
    have huψ_c1 : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (fun x : Sph n ↦ u x * ψ x) := hu_c1.mul hψ_c1
    have hφ₁_cont : Continuous (fun x : Sph n ↦ deriv (fun t ↦ φ t (g x)) (u x)) :=
      continuous_deriv_comp₂_fst hφ_c1 hu.continuous hg_c1.continuous hpos hg_pos
    -- Step 1: Sum Lemma 3.1 (even convex form) weighted by `α k ≥ 0`
    have hsum_magic :
        ∑ k : Fin (n + 1), α k * ((k.1 : ℝ) *
            ∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k.1 u x) ∂σ) ≤
          ∑ k : Fin (n + 1), α k *
            ∫ x : Sph n, u x ^ 2 *
              (elemSymmSupport 1 u x * elemSymmSupport k.1 u x -
                ((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x) ∂σ :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (magic_sigma_k_ineq_even_convex (Nat.lt_succ_iff.mp k.2) hu hconv heven hpos) (hα_nn k)
    -- Step 2: Expand LHS into `u³` and `‖∇u‖²` pieces
    have hL_eq :
        (∑ k : Fin (n + 1), α k * ((k.1 : ℝ) *
            ∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k.1 u x) ∂σ)) =
          ∫ x : Sph n,
            (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
            (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) *
              ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
      have hint_k (k : Fin (n + 1)) :
          Integrable (fun x : Sph n ↦ α k * ((k.1 : ℝ) *
            (‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k.1 u x)))) σ :=
        integrable_of_continuous_toSphere (continuous_const.mul (continuous_const.mul
          (((continuous_euclidGrad hu).norm.pow 2).mul
            (hu.continuous.mul (continuous_elemSymmSupport hu k.1)))))
      have hpull :
          (∑ k : Fin (n + 1), α k * ((k.1 : ℝ) *
              ∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k.1 u x) ∂σ)) =
            ∑ k : Fin (n + 1), ∫ x : Sph n, α k * ((k.1 : ℝ) *
              (‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k.1 u x))) ∂σ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← integral_const_mul, ← integral_const_mul]
      rw [hpull, ← integral_finset_sum_real σ Finset.univ fun k _ ↦ hint_k k]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_euclidGrad_sq_eq hu x]; ring
    -- Step 3: Split RHS into `σ₁` part and `-(k + 1) σ_{k+1}` part
    have hR_split :
        (∑ k : Fin (n + 1), α k *
            ∫ x : Sph n, u x ^ 2 *
              (elemSymmSupport 1 u x * elemSymmSupport k.1 u x -
                ((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x) ∂σ) =
          (∫ x : Sph n, u x * elemSymmSupport 1 u x * ψ x ∂σ) +
          ∑ k : Fin (n + 1), α k * (-((k.1 + 1 : ℕ) : ℝ) *
            ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ) := by
      have hint1 (k : Fin (n + 1)) :
          Integrable (fun x : Sph n ↦
            u x ^ 2 * (elemSymmSupport 1 u x * elemSymmSupport k.1 u x)) σ :=
        integrable_of_continuous_toSphere ((hu.continuous.pow 2).mul
          ((continuous_elemSymmSupport hu 1).mul (continuous_elemSymmSupport hu k.1)))
      have hint2 (k : Fin (n + 1)) :
          Integrable (fun x : Sph n ↦
            u x ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x)) σ :=
        integrable_of_continuous_toSphere ((hu.continuous.pow 2).mul
          (continuous_const.mul (continuous_elemSymmSupport hu (k.1 + 1))))
      have hterm (k : Fin (n + 1)) :
          α k * (∫ x : Sph n, u x ^ 2 *
              (elemSymmSupport 1 u x * elemSymmSupport k.1 u x -
                ((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x) ∂σ) =
            (∫ x : Sph n, α k * (u x ^ 2 * (elemSymmSupport 1 u x * elemSymmSupport k.1 u x)) ∂σ) +
              α k * (-((k.1 + 1 : ℕ) : ℝ) *
                ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ) := by
        have hsub : (fun x : Sph n ↦ u x ^ 2 * (elemSymmSupport 1 u x * elemSymmSupport k.1 u x -
              ((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x)) =
            fun x : Sph n ↦ u x ^ 2 * (elemSymmSupport 1 u x * elemSymmSupport k.1 u x) -
              u x ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x) :=
          funext fun _ ↦ mul_sub _ _ _
        rw [hsub, integral_sub (hint1 k) (hint2 k), integral_const_mul,
          show (∫ x : Sph n, u x ^ 2 * (((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x) ∂σ) =
            ((k.1 + 1 : ℕ) : ℝ) * ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ by
              rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← integral_finset_sum_real σ Finset.univ fun k _ ↦ (hint1 k).const_mul (α k)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hfactor : (∑ k : Fin (n + 1),
            α k * (u x ^ 2 * (elemSymmSupport 1 u x * elemSymmSupport k.1 u x))) =
          u x * elemSymmSupport 1 u x *
            (∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, heq x]
    -- Step 4: Bound the `σ₁` integral via integration by parts on `S^n`
    have hR1_le :
        (∫ x : Sph n, u x * elemSymmSupport 1 u x * ψ x ∂σ) ≤
          ∫ x : Sph n, (n : ℝ) * u x ^ 2 * ψ x -
            (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
              ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
      have hsplit1 :
          (∫ x : Sph n, u x * elemSymmSupport 1 u x * ψ x ∂σ) =
            (∫ x : Sph n, (n : ℝ) * u x ^ 2 * ψ x ∂σ) +
            (∫ x : Sph n, (u x * ψ x) * TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x ∂σ) := by
        have hint_a : Integrable (fun x : Sph n ↦ (n : ℝ) * u x ^ 2 * ψ x) σ :=
          integrable_of_continuous_toSphere
            ((continuous_const.mul (hu.continuous.pow 2)).mul hψ_c1.continuous)
        have hint_b : Integrable (fun x : Sph n ↦
            (u x * ψ x) * TauCeti.Manifold.laplaceBeltrami (𝓡 n) u x) σ :=
          integrable_of_continuous_toSphere
            (huψ_c1.continuous.mul (continuous_laplaceBeltrami hu))
        rw [← integral_add hint_a hint_b]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [elemSymmSupport_one_eq_laplaceBeltrami_add hu x]; ring
      rw [hsplit1, integral_mul_laplaceBeltrami_toSphere huψ_c1 hu]
      have hint_a : Integrable (fun x : Sph n ↦ (n : ℝ) * u x ^ 2 * ψ x) σ :=
        integrable_of_continuous_toSphere
          ((continuous_const.mul (hu.continuous.pow 2)).mul hψ_c1.continuous)
      have hint_g : Integrable (fun x : Sph n ↦
          ⟪TauCeti.Manifold.mgradient (𝓡 n) (fun y ↦ u y * ψ y) x,
            TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ) σ :=
        integrable_of_continuous_toSphere (TauCeti.Manifold.continuous_inner_mgradient huψ_c1 hu_c1)
      have hint_rhs : Integrable (fun x : Sph n ↦
          (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
            ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) σ :=
        integrable_of_continuous_toSphere
          ((hψ_c1.continuous.add (hu.continuous.mul hφ₁_cont)).mul
            (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1))
      rw [integral_sub hint_a hint_rhs]
      have hge :
          ∫ x : Sph n, (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
              ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ ≤
            ∫ x : Sph n, ⟪TauCeti.Manifold.mgradient (𝓡 n) (fun y ↦ u y * ψ y) x,
              TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ ∂σ := by
        refine integral_mono hint_rhs hint_g fun x ↦ ?_
        have hmu := mgradient_mul_pos (hu_c1.mdifferentiable one_ne_zero x)
          (hψ_c1.mdifferentiable one_ne_zero x) (hpos x) (hψ_pos x)
        have hmψ := mgradient_comp₂ hφ_c1 (hu_c1.mdifferentiable one_ne_zero x)
          (hg_c1.mdifferentiable one_ne_zero x) (hpos x) (hg_pos x)
        have hgg_nn : 0 ≤ ⟪TauCeti.Manifold.mgradient (𝓡 n) g x,
            TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ := by
          have hmul_eq := norm_euclidGrad_mul_inner_mgradient_norm_euclidGrad_eq hu hg_pos x
          have hnn : 0 ≤ ‖euclidGrad u x‖ * ⟪TauCeti.Manifold.mgradient (𝓡 n) g x,
              TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ := by
            rw [hmul_eq]; exact hconv x _
          exact nonneg_of_mul_nonneg_right hnn (hg_pos x)
        have hd2_nn : 0 ≤ deriv (fun t ↦ φ (u x) t) (g x) :=
          hφ₂ (u x) (g x) (hpos x) (hg_pos x)
        rw [hmu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hmψ, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hnonneg : 0 ≤ u x * (deriv (fun t ↦ φ (u x) t) (g x) *
            ⟪TauCeti.Manifold.mgradient (𝓡 n) g x, TauCeti.Manifold.mgradient (𝓡 n) u x⟫_ℝ) :=
          mul_nonneg (hpos x).le (mul_nonneg hd2_nn hgg_nn)
        linarith
      linarith
    -- Step 5: Bound the `-(k + 1) σ_{k+1}` sum using `neg_mul_integral_sq_elemSymmSupport_succ_eq_of_isConvex`
    have hR2_le :
        (∑ k : Fin (n + 1), α k * (-((k.1 + 1 : ℕ) : ℝ) *
            ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ)) ≤
          ∫ x : Sph n,
            -(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
            2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
      have hterm_le (k : Fin (n + 1)) :
          α k * (-((k.1 + 1 : ℕ) : ℝ) *
              ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ) ≤
            ∫ x : Sph n,
              -(((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * (α k * u x * elemSymmSupport k.1 u x) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
        rw [neg_mul_integral_sq_elemSymmSupport_succ_eq_of_isConvex k.1 hu hconv hpos]
        have htr_eq :
            (∫ x : Sph n, u x ^ 3 * LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ
                (LinearMap.newtonTensor (k.1 + 1) (supportHessian u x)) ∂σ) =
              ∫ x : Sph n, ((n : ℝ) - (k.1 : ℝ)) * u x ^ 3 * elemSymmSupport k.1 u x ∂σ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          have hkn : k.1 ≤ Module.finrank ℝ (ℝ ∙ x.1)ᗮ := by
            rw [finrank_orth_sphere_succ]; exact Nat.lt_succ_iff.mp k.2
          rw [(supportHessian_isSymmetric hu x).trace_newtonTensor_succ hkn,
            finrank_orth_sphere_succ, Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]
          dsimp only [elemSymmSupport]; ring
        have hnt_le :
            (∫ x : Sph n, u x *
                ⟪LinearMap.newtonTensor (k.1 + 1) (supportHessian u x)
                    (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)),
                  TauCeti.sphereTangentEquiv (n := n) x
                    (TauCeti.Manifold.mgradient (𝓡 n) u x)⟫_ℝ ∂σ) ≤
              ∫ x : Sph n, u x * elemSymmSupport k.1 u x *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
          refine integral_mono
            (integrable_of_continuous_toSphere
              (hu.continuous.mul (continuous_inner_newtonTensor_mgradient hu (k.1 + 1))))
            (integrable_of_continuous_toSphere
              ((hu.continuous.mul (continuous_elemSymmSupport hu k.1)).mul
                (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1)))
            fun x ↦ ?_
          let T := supportHessian u x
          let w := TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) u x)
          have hrec : ⟪LinearMap.newtonTensor (k.1 + 1) T w, w⟫_ℝ =
              elemSymmSupport k.1 u x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 -
                ⟪(T ∘ₗ LinearMap.newtonTensor k.1 T) w, w⟫_ℝ := by
            rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
              LinearIsometryEquiv.norm_map]
            rfl
          have hcomp_nn := comp_newtonTensor_nonneg_of_isConvexOnSphere hu hconv k.1 x w
          rw [real_inner_comm] at hcomp_nn
          have hle_inner : ⟪LinearMap.newtonTensor (k.1 + 1) T w, w⟫_ℝ ≤
              elemSymmSupport k.1 u x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 := by
            rw [hrec]; linarith
          calc u x * ⟪LinearMap.newtonTensor (k.1 + 1) T w, w⟫_ℝ
              ≤ u x * (elemSymmSupport k.1 u x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hle_inner (hpos x).le
            _ = u x * elemSymmSupport k.1 u x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 := by
                ring
        have hcomb :
            α k * (-(∫ x : Sph n, ((n : ℝ) - (k.1 : ℝ)) * u x ^ 3 * elemSymmSupport k.1 u x ∂σ) +
                2 * ∫ x : Sph n, u x * elemSymmSupport k.1 u x *
                  ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) =
              ∫ x : Sph n,
                -(((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
                2 * (α k * u x * elemSymmSupport k.1 u x) *
                  ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
          have ha : Integrable (fun x : Sph n ↦
              -(((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x)) σ :=
            integrable_of_continuous_toSphere ((((continuous_const.mul (hu.continuous.pow 3)).mul
              (continuous_elemSymmSupport hu k.1))).neg)
          have hb : Integrable (fun x : Sph n ↦
              2 * (α k * u x * elemSymmSupport k.1 u x) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) σ :=
            integrable_of_continuous_toSphere
              (((continuous_const.mul ((continuous_const.mul hu.continuous).mul
                (continuous_elemSymmSupport hu k.1)))).mul
                (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1))
          rw [integral_add ha hb,
            show (∫ x : Sph n,
                -(((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) ∂σ) =
              -(α k * ∫ x : Sph n, ((n : ℝ) - (k.1 : ℝ)) * u x ^ 3 * elemSymmSupport k.1 u x ∂σ) by
                rw [← integral_const_mul, ← integral_neg]
                exact integral_congr_ae (.of_forall fun _ ↦ by ring),
            show (∫ x : Sph n, 2 * (α k * u x * elemSymmSupport k.1 u x) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) =
              α k * (2 * ∫ x : Sph n, u x * elemSymmSupport k.1 u x *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) by
                rw [← integral_const_mul, ← integral_const_mul]
                exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
          ring
        rw [htr_eq, ← hcomb]
        refine mul_le_mul_of_nonneg_left ?_ (hα_nn k)
        linarith
      calc ∑ k : Fin (n + 1), α k * (-((k.1 + 1 : ℕ) : ℝ) *
              ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ)
          ≤ ∑ k : Fin (n + 1), ∫ x : Sph n,
              -(((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * (α k * u x * elemSymmSupport k.1 u x) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ∫ x : Sph n,
              -(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ := by
            rw [← integral_finset_sum_real σ Finset.univ fun k _ ↦
              integrable_of_continuous_toSphere
                (((((continuous_const.mul (hu.continuous.pow 3)).mul
                  (continuous_elemSymmSupport hu k.1))).neg).add
                  (((continuous_const.mul ((continuous_const.mul hu.continuous).mul
                    (continuous_elemSymmSupport hu k.1)))).mul
                    (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1)))]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
            congr 1
            have h2 : (∑ k : Fin (n + 1), 2 * (α k * u x * elemSymmSupport k.1 u x) *
                  ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) =
                2 * (∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x) *
                  ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [h2, heq x]
    -- Step 6: Combine Steps 1–5; the `u³` terms cancel identically!
    let coeff : Sph n → ℝ := fun x ↦
      (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) -
        ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)
    have hcoeff_cont : Continuous coeff := by
      have hsum_c : Continuous (fun x : Sph n ↦
          ∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) :=
        continuous_finset_sum_real Finset.univ fun k _ ↦
          (continuous_const.mul hu.continuous).mul (continuous_elemSymmSupport hu k.1)
      exact (hsum_c.sub hψ_c1.continuous).add (hu.continuous.mul hφ₁_cont)
    have hcoeff_pos (x : Sph n) : 0 < coeff x := by
      have hsum_ge : (ℓ : ℝ) * ψ x ≤
          ∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x := by
        rw [show ψ x = ∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x from (heq x).symm,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rcases eq_or_lt_of_le (hα_nn k) with h0 | hαpos
        · rw [← h0]; simp
        · have hle : (ℓ : ℝ) ≤ (k.1 : ℝ) := Nat.cast_le.mpr (hℓ_le k hαpos)
          have hnn : 0 ≤ α k * u x * elemSymmSupport k.1 u x :=
            mul_nonneg (mul_nonneg hαpos.le (hpos x).le)
              (elemSymmSupport_nonneg_of_isConvexOnSphere hu hconv k.1 x)
          calc (ℓ : ℝ) * (α k * u x * elemSymmSupport k.1 u x)
              ≤ (k.1 : ℝ) * (α k * u x * elemSymmSupport k.1 u x) :=
                mul_le_mul_of_nonneg_right hle hnn
            _ = (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x := by ring
      have hlog := deriv_log_comp₂_fst hφ_c1 hφ_pos (hpos x) (hg_pos x)
      have hpos_hyp := hφ₁ (u x) (g x) (hpos x) (hg_pos x)
      have hprod_pos : 0 < ψ x * ((ℓ : ℝ) - 1 + u x * deriv (fun t ↦ Real.log (φ t (g x))) (u x)) :=
        mul_pos (hψ_pos x) hpos_hyp
      have hprod_eq : ψ x * ((ℓ : ℝ) - 1 + u x * deriv (fun t ↦ Real.log (φ t (g x))) (u x)) =
          ((ℓ : ℝ) - 1) * ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x) := by
        rw [hlog]
        have hne : ψ x ≠ 0 := (hψ_pos x).ne'
        dsimp only [ψ] at hne ⊢
        field_simp [hne]
      dsimp only [coeff]
      linarith
    have hint_le_zero :
        ∫ x : Sph n, coeff x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ ≤ 0 := by
      have hint_L : Integrable (fun x : Sph n ↦
          (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
          (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) *
            ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) σ := by
        have h1 : Continuous (fun x : Sph n ↦
            ∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x ^ 3 * elemSymmSupport k.1 u x) :=
          continuous_finset_sum_real Finset.univ fun k _ ↦
            (continuous_const.mul (hu.continuous.pow 3)).mul (continuous_elemSymmSupport hu k.1)
        have h2 : Continuous (fun x : Sph n ↦
            ∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) :=
          continuous_finset_sum_real Finset.univ fun k _ ↦
            (continuous_const.mul hu.continuous).mul (continuous_elemSymmSupport hu k.1)
        exact integrable_of_continuous_toSphere
          (h1.add (h2.mul (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1)))
      have hint_R1 : Integrable (fun x : Sph n ↦ (n : ℝ) * u x ^ 2 * ψ x -
          (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
            ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) σ :=
        integrable_of_continuous_toSphere
          (((continuous_const.mul (hu.continuous.pow 2)).mul hψ_c1.continuous).sub
            ((hψ_c1.continuous.add (hu.continuous.mul hφ₁_cont)).mul
              (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1)))
      have hint_R2 : Integrable (fun x : Sph n ↦
          -(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
          2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) σ := by
        have h1 : Continuous (fun x : Sph n ↦
            ∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) :=
          continuous_finset_sum_real Finset.univ fun k _ ↦
            (continuous_const.mul (hu.continuous.pow 3)).mul (continuous_elemSymmSupport hu k.1)
        exact integrable_of_continuous_toSphere
          (h1.neg.add ((continuous_const.mul hψ_c1.continuous).mul
            (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1)))
      have htot :
          (∫ x : Sph n,
              (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) ≤
            (∫ x : Sph n, (n : ℝ) * u x ^ 2 * ψ x -
              (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) +
            (∫ x : Sph n,
              -(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) := by
        calc _ = ∑ k : Fin (n + 1), α k * ((k.1 : ℝ) *
              ∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k.1 u x) ∂σ) := hL_eq.symm
          _ ≤ ∑ k : Fin (n + 1), α k * ∫ x : Sph n, u x ^ 2 *
              (elemSymmSupport 1 u x * elemSymmSupport k.1 u x -
                ((k.1 + 1 : ℕ) : ℝ) * elemSymmSupport (k.1 + 1) u x) ∂σ := hsum_magic
          _ = (∫ x : Sph n, u x * elemSymmSupport 1 u x * ψ x ∂σ) +
              ∑ k : Fin (n + 1), α k * (-((k.1 + 1 : ℕ) : ℝ) *
                ∫ x : Sph n, u x ^ 2 * elemSymmSupport (k.1 + 1) u x ∂σ) := hR_split
          _ ≤ _ := add_le_add hR1_le hR2_le
      have hdiff_eq :
          (∫ x : Sph n, coeff x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) =
            (∫ x : Sph n,
              (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              (∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x * elemSymmSupport k.1 u x) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) -
            ((∫ x : Sph n, (n : ℝ) * u x ^ 2 * ψ x -
              (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) +
            (∫ x : Sph n,
              -(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ)) := by
        have hR12 :
            (∫ x : Sph n, (n : ℝ) * u x ^ 2 * ψ x -
              (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) +
            (∫ x : Sph n,
              -(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ) =
            ∫ x : Sph n, ((n : ℝ) * u x ^ 2 * ψ x -
              (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) +
              (-(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) ∂σ :=
          (integral_add hint_R1 hint_R2).symm
        have hint_R12 : Integrable (fun x : Sph n ↦ ((n : ℝ) * u x ^ 2 * ψ x -
              (ψ x + u x * deriv (fun t ↦ φ t (g x)) (u x)) *
                ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) +
              (-(∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) +
              2 * ψ x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2)) σ :=
          hint_R1.add hint_R2
        rw [hR12, ← integral_sub hint_L hint_R12]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        have hu3_cancel :
            (n : ℝ) * u x ^ 2 * ψ x -
              (∑ k : Fin (n + 1), ((n : ℝ) - (k.1 : ℝ)) * α k * u x ^ 3 * elemSymmSupport k.1 u x) =
              ∑ k : Fin (n + 1), (k.1 : ℝ) * α k * u x ^ 3 * elemSymmSupport k.1 u x := by
          rw [show ψ x = ∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x from (heq x).symm,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp only [coeff]
        linarith
      linarith
    -- Step 7: Conclude `mgradient u ≡ 0`, hence `u` is constant on `S^n`
    have hF_cont : Continuous (fun x : Sph n ↦ coeff x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2) :=
      hcoeff_cont.mul (TauCeti.Manifold.continuous_norm_sq_mgradient hu_c1)
    have hF_nn (x : Sph n) : 0 ≤ coeff x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 :=
      mul_nonneg (hcoeff_pos x).le (sq_nonneg _)
    have hint_zero : ∫ x : Sph n, coeff x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂σ = 0 :=
      le_antisymm hint_le_zero (integral_nonneg hF_nn)
    have hall_zero := congrFun ((hF_cont.ae_eq_iff_eq σ continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg_ae (.of_forall hF_nn)
        (integrable_of_continuous_toSphere hF_cont)).mp hint_zero))
    have hgrad_zero (x : Sph n) : TauCeti.Manifold.mgradient (𝓡 n) u x = 0 := by
      have hx0 : coeff x * ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 = 0 := hall_zero x
      have hsq0 := (mul_eq_zero.mp hx0).resolve_left (hcoeff_pos x).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    obtain ⟨c, hc⟩ := eq_const_of_mgradient_eq_zero_sphere hn hu_c1 hgrad_zero
    exact ⟨c, by rw [← hc (northPole n)]; exact hpos (northPole n), hc⟩

/-- **Theorem 1.1 (`\label{sigma k soliton}`, exact paper statement)** with at least two nonzero
coefficients `α_k` and `ℓ = min {k : α_k > 0}` defined via `Nat.find`. -/
theorem theorem_1_1_sigma_k_soliton {n : ℕ} {φ : ℝ → ℝ → ℝ}
    (hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0))
    (hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y)
    {α : Fin (n + 1) → ℝ} (hα_nn : ∀ k : Fin (n + 1), 0 ≤ α k)
    (hα_two : ∃ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ ∧ 0 < α k₁ ∧ 0 < α k₂)
    (hφ₁ : ∀ x y : ℝ, 0 < x → 0 < y →
      let _ : DecidablePred fun k : ℕ ↦ ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩ :=
    Classical.decPred fun k : ℕ ↦ ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩
      let ℓ := Nat.find (show ∃ k : ℕ, ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩ from
        let ⟨k₁, _, _, hk₁, _⟩ := hα_two; ⟨k₁.1, k₁.2, hk₁⟩)
      0 < (ℓ : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x)
    (hφ₂ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (heven : IsEvenOnSphere u) (hpos : ∀ x : Sph n, 0 < u x)
    (heq : ∀ x : Sph n, ∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x =
      φ (u x) ‖euclidGrad u x‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Sph n, u x = c := by
  let _ : DecidablePred fun k : ℕ ↦ ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩ :=
    Classical.decPred fun k : ℕ ↦ ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩
  have hex : ∃ k : ℕ, ∃ hk : k < n + 1, 0 < α ⟨k, hk⟩ :=
    let ⟨k₁, _, _, hk₁, _⟩ := hα_two; ⟨k₁.1, k₁.2, hk₁⟩
  let ℓ : ℕ := Nat.find hex
  have hℓ_le : ∀ k : Fin (n + 1), 0 < α k → ℓ ≤ k.1 := fun k hk ↦
    Nat.find_min' hex ⟨k.2, hk⟩
  exact sigma_k_soliton_const hφ_c1 hφ_pos hα_nn hℓ_le hφ₁ hφ₂ hu hconv heven hpos heq

/-! ### Firey's (1974) kinematic measure uniqueness corollary -/

/-- **Firey's (1974) uniqueness for linear combinations of elementary symmetric curvature functions**:
if `α_0 = 0`, `α_k ≥ 0`, `c > 0`, and `0 < u ∈ C²(S^n)` is even and convex solving
$$\sum_{k=1}^n \alpha_k \sigma_k(A[u]) = c \quad \text{on } \mathbb{S}^n,$$
then `u` is constant on `S^n`. -/
theorem firey_kinematic_uniqueness {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_nn : ∀ k : Fin (n + 1), 0 ≤ α k) (hα0 : α 0 = 0) {c : ℝ} (hc : 0 < c)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (heven : IsEvenOnSphere u) (hpos : ∀ x : Sph n, 0 < u x)
    (heq : ∀ x : Sph n, ∑ k : Fin (n + 1), α k * elemSymmSupport k.1 u x = c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Sph n, u x = r := by
  let φ : ℝ → ℝ → ℝ := fun x _ ↦ c * x
  have hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) :=
    (contDiff_const.mul contDiff_fst).contDiffOn
  have hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y := fun _ _ hx _ ↦ mul_pos hc hx
  have hℓ_le : ∀ k : Fin (n + 1), 0 < α k → 1 ≤ k.1 := fun k hk ↦ by
    by_contra hlt
    have hk0 : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hk0, hα0] at hk
    exact lt_irrefl 0 hk
  have hφ₁ : ∀ x y : ℝ, 0 < x → 0 < y →
      0 < ((1 : ℕ) : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x := fun x y hx hy ↦ by
    have hlog := deriv_log_comp₂_fst hφ_c1 hφ_pos hx hy
    have hd1 : deriv (fun t : ℝ ↦ c * t) x = c := by simp
    rw [hlog, show deriv (fun t ↦ φ t y) x = c from hd1]
    dsimp only [φ]
    have hxne : x ≠ 0 := hx.ne'
    have hcne : c ≠ 0 := hc.ne'
    have hval : ((1 : ℕ) : ℝ) - 1 + x * ((c * x)⁻¹ * c) = 1 := by
      simp only [Nat.cast_one, sub_self, zero_add]
      field_simp [hxne, hcne]
    rw [hval]; exact zero_lt_one
  have hφ₂ : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y := fun x y _ _ ↦ by
    simp [φ]
  have heq' : ∀ x : Sph n, ∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x =
      φ (u x) ‖euclidGrad u x‖ := fun x ↦ by
    have hmul : (∑ k : Fin (n + 1), α k * u x * elemSymmSupport k.1 u x) =
        (∑ k : Fin (n + 1), α k * elemSymmSupport k.1 u x) * u x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, heq x]
  exact sigma_k_soliton_const hφ_c1 hφ_pos hα_nn hℓ_le hφ₁ hφ₂ hu hconv heven hpos heq'

/-- **Firey's (1974) uniqueness for origin-symmetric `C²_+` convex bodies** (`1 ≤ n`):
if `∑_{k=1}^n α_k σ_k(A[h_K]) = c > 0` on `S^n`, then `K` is an origin-centered Euclidean ball. -/
theorem firey_kinematic_uniqueness_convexBody {n : ℕ} (hn : 1 ≤ n)
    {α : Fin (n + 1) → ℝ} (hα_nn : ∀ k : Fin (n + 1), 0 ≤ α k) (hα0 : α 0 = 0)
    {c : ℝ} (hc : 0 < c) {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    (hsym : K.IsOriginSymmetric)
    (h0 : (0 : Euc n) ∈ interior (K : Set (Euc n)))
    (heq : ∀ x : Sph n,
      ∑ k : Fin (n + 1), α k * LinearMap.elemSymm k.1 (tangentialHessian K.innerSupportFun x.1) = c) :
    ∃ (r : ℝ) (hr : 0 < r),
      K = ConvexBody.closedBall (0 : Euc n) r hr.le ∧
        (K : Set (Euc n)) = Metric.closedBall 0 r ∧
        frontier (K : Set (Euc n)) = Metric.sphere 0 r := by
  let u : Sph n → ℝ := K.innerSupportFun ∘ Subtype.val
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u := contMDiff_comp_coe_sphere_of_contDiffOn (isC2Plus_iff.mp hK).1
  have hconv : IsConvexOnSphere u := fun x w ↦ by
    rw [supportHessian_innerSupportFun]
    by_cases hw : w = 0
    · simp [hw]
    · have hpos := (isC2Plus_iff.mp hK).2 x w hw
      rw [← coe_tangentialHessian_eq (isC2Plus_iff.mp hK).1
          (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (sphere_val_ne_zero x) w,
        ← Submodule.coe_inner, real_inner_comm] at hpos
      exact hpos.le
  have heven : IsEvenOnSphere u := fun x ↦ by
    change K.innerSupportFun (-x.1) = K.innerSupportFun x.1
    have hle_sym : ∀ v : Euc n, K.innerSupportFun (-v) ≤ K.innerSupportFun v := fun v ↦ by
      refine K.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
      simpa [inner_neg_left, inner_neg_right] using K.inner_le_innerSupportFun v (hsym y hy)
    exact le_antisymm (hle_sym x.1) (by simpa using hle_sym (-x.1))
  have hpos : ∀ x : Sph n, 0 < u x := fun x ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hmem : (δ / 2 : ℝ) • x.1 ∈ (K : Set (Euc n)) := hball (by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere x, mul_one,
        Real.norm_of_nonneg (half_pos hδ).le]
      exact half_lt_self hδ)
    have hle := K.inner_le_innerSupportFun x.1 hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
      mul_one] at hle
    exact lt_of_lt_of_le (half_pos hδ) hle
  have heq' : ∀ x : Sph n, ∑ k : Fin (n + 1), α k * elemSymmSupport k.1 u x = c := fun x ↦ by
    have hsh : supportHessian u x = tangentialHessian K.innerSupportFun x.1 :=
      supportHessian_innerSupportFun K x
    simpa only [elemSymmSupport, hsh] using heq x
  obtain ⟨r, _, hr_eq⟩ := firey_kinematic_uniqueness hα_nn hα0 hc hu hconv heven hpos heq'
  exact ⟨r, eq_closedBall_of_innerSupportFun_eq_const_of_isC2Plus hn hK hr_eq⟩

/-! ### Concrete `[Nontrivial]` active positive witness on `S²` -/

/-- Concrete active positive witness for Theorem 1.1 on `S²`: `u ≡ 1`, `α = ![0, 1, 1]`
(so `ℓ = 1`, two nonzero entries `α₁ = α₂ = 1`), and `φ(x, y) = 3 x²` satisfy every hypothesis
of `theorem_1_1_sigma_k_soliton` and yield `u ≡ 1`. -/
theorem theorem_1_1_unit_sphere_witness :
    let α : Fin 3 → ℝ := ![0, 1, 1]
    let φ : ℝ → ℝ → ℝ := fun x _ ↦ 3 * x ^ 2
    let u : Sph 2 → ℝ := fun _ ↦ 1
    ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y) ∧
      (∀ k : Fin 3, 0 ≤ α k) ∧
      (∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ 0 < α k₁ ∧ 0 < α k₂) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        0 < ((1 : ℕ) : ℝ) - 1 + x * deriv (fun t ↦ Real.log (φ t y)) x) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ deriv (fun t ↦ φ x t) y) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) 2 u ∧ IsConvexOnSphere u ∧ IsEvenOnSphere u ∧
      (∀ x : Sph 2, 0 < u x) ∧
      (∀ x : Sph 2, ∑ k : Fin 3, α k * u x * elemSymmSupport k.1 u x = φ (u x) ‖euclidGrad u x‖) := by
  intro α φ u
  have hφ_c1 : ContDiffOn ℝ 1 (Function.uncurry φ) (Ioi 0 ×ˢ Ioi 0) :=
    (contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn
  have hφ_pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < φ x y := fun x _ hx _ ↦ by
    dsimp only [φ]; positivity
  have hhom : homogExt u = fun z : Euc 2 ↦ ‖z‖ := by
    funext z; by_cases hz : z = 0
    · simp [homogExt, hz]
    · simp [homogExt, hz, u]
  have hhess (x : Sph 2) : supportHessian u x = LinearMap.id := by
    dsimp only [supportHessian]
    rw [hhom]
    exact tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere x)
  have hσ (k : ℕ) (x : Sph 2) : elemSymmSupport k u x = (Nat.choose 2 k : ℝ) := by
    rw [elemSymmSupport, hhess x, LinearMap.elemSymm_id, finrank_orth_sphere_succ]
  refine ⟨hφ_c1, hφ_pos, ?_, ?_, ?_, ?_, contMDiff_const, ?_, fun _ ↦ rfl, fun _ ↦ zero_lt_one, ?_⟩
  · intro k; fin_cases k <;> norm_num [α]
  · exact ⟨1, 2, by decide, by norm_num [α], by norm_num [α]⟩
  · intro x y hx hy
    have hlog := deriv_log_comp₂_fst hφ_c1 hφ_pos hx hy
    have hd1 : deriv (fun t : ℝ ↦ 3 * t ^ 2) x = 6 * x := by
      rw [((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).deriv]; ring
    rw [hlog, show deriv (fun t ↦ φ t y) x = 6 * x from hd1]
    dsimp only [φ]
    have hxne : x ≠ 0 := hx.ne'
    have hval : ((1 : ℕ) : ℝ) - 1 + x * ((3 * x ^ 2)⁻¹ * (6 * x)) = 2 := by
      field_simp [hxne]; ring
    rw [hval]; norm_num
  · intro x y _ _; simp [φ]
  · intro x w; rw [hhess x, LinearMap.id_apply, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  · intro x
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hσ 0 x, hσ 1 x, hσ 2 x]
    norm_num [α, φ, u]

end MainTheorem

end NonHomogeneousCurvature
