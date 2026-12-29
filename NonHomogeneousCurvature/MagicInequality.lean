/-
  Lemma 3.1 (Magic Spectral Inequality) for `C²_+` convex bodies (without `C³`)
  and for all positive convex `C²` functions on `S^n`.
-/
import NonHomogeneousCurvature.Background
import PaperLib.Geometry.Convex.MixedVolume.WeightedPoincare
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold Pointwise

namespace NonHomogeneousCurvature

open _root_.ConvexBody

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Extending `weighted_poincare_sub_le` from `C²` to `C¹` via mollification -/

section MollifyPoincare

private def radialExtendSphere {n : ℕ} (f : Sph n → ℝ) (z : Euc n) : ℝ :=
  if hz : z = 0 then 0 else f (unitDir hz)

private lemma radialExtendSphere_coe {n : ℕ} (f : Sph n → ℝ) (u : Sph n) :
    radialExtendSphere f u.1 = f u := by
  have hu : u.1 ≠ 0 := sphere_val_ne_zero u
  simp only [radialExtendSphere, hu, ↓reduceDIte]
  exact congrArg f (Subtype.ext (by simp [unitDir, norm_eq_of_mem_sphere u]))

private lemma inv_norm_smul_eq_normalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x = NormedSpace.normalize x := by
  refine (smul_right_inj (norm_pos_iff.mpr hx).ne').mp ?_
  rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul,
    NormedSpace.norm_smul_normalize]

private lemma contDiffOn_radialExtendSphere_one {n : ℕ} {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    ContDiffOn ℝ 1 (radialExtendSphere f) ({0}ᶜ : Set (Euc n)) := by
  let U : TopologicalSpace.Opens (Euc n) := TauCeti.puncturedSpace (Euc n)
  have hcomp : ContMDiff 𝓘(ℝ, Euc n) 𝓘(ℝ) 1
      (f ∘ fun z : U ↦ (⟨NormedSpace.normalize (z : Euc n),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2
          (TauCeti.mem_puncturedSpace.mp z.property))⟩ : Sph n)) :=
    hf.comp (TauCeti.contMDiff_normalize_sphere (E := Euc n) (n := n) (m := 1))
  have heq : (radialExtendSphere f ∘ (Subtype.val : U → Euc n)) =
      (f ∘ fun z : U ↦ (⟨NormedSpace.normalize (z : Euc n),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2
          (TauCeti.mem_puncturedSpace.mp z.property))⟩ : Sph n)) := by
    funext z
    have hz0 : (z : Euc n) ≠ 0 := TauCeti.mem_puncturedSpace.mp z.property
    simp only [Function.comp_apply, radialExtendSphere, hz0, ↓reduceDIte]
    exact congrArg f (Subtype.ext (inv_norm_smul_eq_normalize hz0))
  intro x hx
  let z : U := ⟨x, TauCeti.mem_puncturedSpace.mpr hx⟩
  have hmd_sub : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ) 1
      (radialExtendSphere f ∘ (Subtype.val : U → Euc n)) z := by
    rw [heq]; exact hcomp.contMDiffAt
  have hmd : ContMDiffAt 𝓘(ℝ, Euc n) 𝓘(ℝ) 1 (radialExtendSphere f) x :=
    contMDiffAt_subtype_iff.mp hmd_sub
  exact (contMDiffAt_iff_contDiffAt.mp hmd).contDiffWithinAt

private def smoothBump {n : ℕ} (ε : ℝ) (y : Euc n) : ℝ :=
  Real.smoothTransition (1 - ‖y‖ ^ 2 / ε ^ 2)

private lemma contDiff_smoothBump {n : ℕ} {ε : ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBump (n := n) ε) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (ε ^ 2)))

private lemma smoothBump_nonneg {n : ℕ} (ε : ℝ) (y : Euc n) : 0 ≤ smoothBump ε y :=
  Real.smoothTransition.nonneg _

private lemma smoothBump_zero_of_le_norm {n : ℕ} {ε : ℝ} (hε : 0 < ε) {y : Euc n}
    (hy : ε ≤ ‖y‖) : smoothBump ε y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hε)]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg y]) hy]

private lemma hasCompactSupport_smoothBump {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (smoothBump (n := n) ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun y hy ↦ by
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact Function.mem_support.mp hy (smoothBump_zero_of_le_norm hε hnot.le)

private lemma integral_smoothBump_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : Euc n, smoothBump ε y :=
  (integral_pos_iff_support_of_nonneg (smoothBump_nonneg ε)
    (contDiff_smoothBump.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_smoothBump hε))).mpr <|
    (isOpen_ne.preimage contDiff_smoothBump.continuous).measure_pos volume
      ⟨0, by simp [smoothBump]⟩

private lemma integral_smoothBump_closedBall {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (∫ y : Metric.closedBall (0 : Euc n) ε, smoothBump ε y.1
        ∂(volume.comap Subtype.val)) = ∫ y : Euc n, smoothBump ε y := by
  rw [MeasureTheory.integral_subtype_comap measurableSet_closedBall (smoothBump ε)]
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
    smoothBump_zero_of_le_norm hε (le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hy))

private def mollifySphere {n : ℕ} (f : Sph n → ℝ) (ε : ℝ) (x : Euc n) : ℝ :=
  (∫ y : Euc n, smoothBump ε y)⁻¹ *
    ∫ y : Euc n, radialExtendSphere f (x - y) * smoothBump ε y

private def annulusCompact (n : ℕ) : Set (Euc n) :=
  {z : Euc n | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (3 / 2 : ℝ)}

private lemma isCompact_annulusCompact (n : ℕ) : IsCompact (annulusCompact n) := by
  have hcl : IsClosed {z : Euc n | (1 / 2 : ℝ) ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm
  have hsub : annulusCompact n = Metric.closedBall (0 : Euc n) (3 / 2) ∩
      {z : Euc n | (1 / 2 : ℝ) ≤ ‖z‖} := by
    ext z; simp [annulusCompact, and_comm]
  rw [hsub]
  exact (isCompact_closedBall (0 : Euc n) (3 / 2)).inter_right hcl

private lemma annulusCompact_subset_compl_zero (n : ℕ) :
    annulusCompact n ⊆ ({0}ᶜ : Set (Euc n)) := fun z hz h0 ↦ by
  have hz' : (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (3 / 2 : ℝ) := hz
  rw [Set.mem_singleton_iff.mp h0, norm_zero] at hz'
  linarith [hz'.1]

private lemma sub_mem_annulusCompact {n : ℕ} {x y : Euc n} (hx1 : (3 / 4 : ℝ) < ‖x‖)
    (hx2 : ‖x‖ < (5 / 4 : ℝ)) (hy : ‖y‖ ≤ (1 / 8 : ℝ)) :
    x - y ∈ annulusCompact n := by
  constructor
  · have htri := norm_add_le (x - y) y
    rw [sub_add_cancel] at htri
    linarith
  · have htri := norm_sub_le x y
    linarith

private lemma mollifySphere_eq_closedBall {n : ℕ} (f : Sph n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : Euc n) :
    mollifySphere f ε x =
      (∫ y : Euc n, smoothBump ε y)⁻¹ *
        ∫ y : Metric.closedBall (0 : Euc n) ε,
          smoothBump ε y.1 • radialExtendSphere f (x - y.1) ∂(volume.comap Subtype.val) := by
  unfold mollifySphere
  congr 1
  rw [MeasureTheory.integral_subtype_comap measurableSet_closedBall
    (fun y : Euc n ↦ smoothBump ε y • radialExtendSphere f (x - y))]
  have heq : (fun y : Euc n ↦ smoothBump ε y • radialExtendSphere f (x - y)) =
      fun y : Euc n ↦ radialExtendSphere f (x - y) * smoothBump ε y :=
    funext fun y ↦ by simp [smul_eq_mul, mul_comm]
  rw [heq]
  exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    have hgt : ε < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
    simp [smoothBump_zero_of_le_norm hε hgt.le]).symm

private lemma contMDiff_mollifySphere_two {n : ℕ} {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun u : Sph n ↦ mollifySphere f ε u.1) := by
  let U : Set (Euc n) := {x : Euc n | (3 / 4 : ℝ) < ‖x‖ ∧ ‖x‖ < (5 / 4 : ℝ)}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const (y := (3 / 4 : ℝ))) continuous_norm).inter
      (isOpen_lt continuous_norm (continuous_const (y := (5 / 4 : ℝ))))
  let A := annulusCompact n
  have hA_comp : IsCompact A := isCompact_annulusCompact n
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  let μA : Measure A := volume.comap Subtype.val
  have hf_cont : ContinuousOn (radialExtendSphere f) A :=
    (contDiffOn_radialExtendSphere_one hf).continuousOn.mono (annulusCompact_subset_compl_zero n)
  have hg_int : Integrable (fun z : A ↦ radialExtendSphere f z.1) μA :=
    (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n))) hA_comp.measurableSet).mp
      (hf_cont.integrableOn_compact hA_comp)
  let F : Euc n × Euc n → ℝ := fun p ↦ smoothBump ε (p.1 - p.2)
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F Set.univ :=
    (contDiff_smoothBump.comp (contDiff_fst.sub contDiff_snd)).contDiffOn
  have hint_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Euc n ↦ ∫ z : A, (radialExtendSphere f z.1) • F (x, z.1) ∂μA) U :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtypeVal isOpen_univ
      hF_smooth (fun _ _ _ ↦ Set.mem_univ _)
  have hcongr : Set.EqOn (mollifySphere f ε)
      (fun x : Euc n ↦ (∫ y : Euc n, smoothBump ε y)⁻¹ *
        ∫ z : A, (radialExtendSphere f z.1) • F (x, z.1) ∂μA) U := by
    intro x hx
    unfold mollifySphere
    congr 1
    have hchg : (∫ y : Euc n, radialExtendSphere f (x - y) * smoothBump ε y) =
        ∫ z : Euc n, radialExtendSphere f z * smoothBump ε (x - z) := by
      have hsub := MeasureTheory.integral_sub_left_eq_self (μ := (volume : Measure (Euc n)))
        (fun z ↦ radialExtendSphere f z * smoothBump ε (x - z)) x
      simpa [sub_sub_cancel] using hsub
    rw [hchg]
    have hzero : ∀ z ∉ A, radialExtendSphere f z * smoothBump ε (x - z) = 0 := by
      intro z hz
      have hge : ε ≤ ‖x - z‖ := by
        by_contra hlt
        have hlt' : ‖x - z‖ < ε := lt_of_not_ge hlt
        have hle8 : ‖x - z‖ ≤ (1 / 8 : ℝ) := le_trans hlt'.le hε8.le
        have hmem : x - (x - z) ∈ A := sub_mem_annulusCompact hx.1 hx.2 hle8
        rw [sub_sub_cancel] at hmem
        exact hz hmem
      simp [smoothBump_zero_of_le_norm hε hge]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← MeasureTheory.integral_subtype_comap hA_comp.measurableSet]
    rfl
  have hcdU : ContDiffOn ℝ 2 (mollifySphere f ε) U :=
    ((contDiffOn_const.mul hint_smooth).of_le (by simp)).congr hcongr
  intro u
  have huU : u.1 ∈ U := by
    change (3 / 4 : ℝ) < ‖u.1‖ ∧ ‖u.1‖ < (5 / 4 : ℝ)
    rw [norm_eq_of_mem_sphere u]; norm_num
  exact (hcdU.contDiffAt (hU_open.mem_nhds huU)).contMDiffAt.comp u (contMDiff_coe_sphere u)

private lemma hasFDerivAt_mollifySphere {n : ℕ} {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) (u : Sph n) :
    HasFDerivAt (mollifySphere f ε)
      ((∫ y : Euc n, smoothBump ε y)⁻¹ •
        ∫ y : Metric.closedBall (0 : Euc n) ε,
          smoothBump ε y.1 • fderiv ℝ (radialExtendSphere f) (u.1 - y.1)
          ∂(volume.comap Subtype.val)) u.1 := by
  let B := Metric.closedBall (0 : Euc n) ε
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) ε)
  let μB : Measure B := volume.comap Subtype.val
  have hg_int : Integrable (fun y : B ↦ smoothBump ε y.1) μB :=
    (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
      measurableSet_closedBall).mp
      (contDiff_smoothBump.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc n) ε))
  let W : Set (Euc n × Euc n) := {p : Euc n × Euc n | p.1 - p.2 ≠ 0}
  have hW_open : IsOpen W := isClosed_singleton.isOpen_compl.preimage (continuous_fst.sub continuous_snd)
  let G : Euc n × Euc n → ℝ := fun p ↦ radialExtendSphere f (p.1 - p.2)
  have hG_c1 : ContDiffOn ℝ 1 G W :=
    (contDiffOn_radialExtendSphere_one hf).comp (contDiff_fst.sub contDiff_snd).contDiffOn
      fun _ hp ↦ hp
  have huW : ∀ y : B, (u.1, y.1) ∈ W := fun y ↦
    annulusCompact_subset_compl_zero n (sub_mem_annulusCompact
      (by rw [norm_eq_of_mem_sphere u]; norm_num)
      (by rw [norm_eq_of_mem_sphere u]; norm_num)
      (le_trans (mem_closedBall_zero_iff.mp y.2) hε8.le))
  have hfd_int := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_int continuous_subtypeVal
    hW_open hG_c1 huW
  have hfd_eq : ∀ y : B,
      fderiv ℝ (fun x : Euc n ↦ G (x, y.1)) u.1 = fderiv ℝ (radialExtendSphere f) (u.1 - y.1) := by
    intro y
    have hd : DifferentiableAt ℝ (radialExtendSphere f) (u.1 - y.1) :=
      ((contDiffOn_radialExtendSphere_one hf).contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds (huW y))).differentiableAt one_ne_zero
    have hcomp := hd.hasFDerivAt.comp u.1 ((hasFDerivAt_id u.1).sub_const y.1)
    simpa [G, Function.comp_def] using hcomp.fderiv
  have hcongr : mollifySphere f ε =
      fun x : Euc n ↦ (∫ y : Euc n, smoothBump ε y)⁻¹ *
        ∫ y : B, smoothBump ε y.1 • G (x, y.1) ∂μB :=
    funext fun x ↦ mollifySphere_eq_closedBall f hε x
  rw [hcongr]
  simpa only [hfd_eq] using hfd_int.const_mul (∫ y : Euc n, smoothBump ε y)⁻¹

private lemma gradient_mollifySphere_eq {n : ℕ} {f : Sph n → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) (u : Sph n) :
    gradient (mollifySphere f ε) u.1 =
      (∫ y : Euc n, smoothBump ε y)⁻¹ •
        ∫ y : Metric.closedBall (0 : Euc n) ε,
          smoothBump ε y.1 • gradient (radialExtendSphere f) (u.1 - y.1)
          ∂(volume.comap Subtype.val) := by
  let B := Metric.closedBall (0 : Euc n) ε
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) ε)
  let μB : Measure B := volume.comap Subtype.val
  have hg_int : Integrable (fun y : B ↦ smoothBump ε y.1) μB :=
    (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
      measurableSet_closedBall).mp
      (contDiff_smoothBump.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc n) ε))
  let W : Set (Euc n × Euc n) := {p : Euc n × Euc n | p.1 - p.2 ≠ 0}
  have huW : ∀ y : B, (u.1, y.1) ∈ W := fun y ↦
    annulusCompact_subset_compl_zero n (sub_mem_annulusCompact
      (by rw [norm_eq_of_mem_sphere u]; norm_num)
      (by rw [norm_eq_of_mem_sphere u]; norm_num)
      (le_trans (mem_closedBall_zero_iff.mp y.2) hε8.le))
  have hint_fd : Integrable (fun y : B ↦ smoothBump ε y.1 •
      fderiv ℝ (radialExtendSphere f) (u.1 - y.1)) μB := by
    have hcont_fd : ContinuousOn (fun p : Euc n × Euc n ↦
        fderiv ℝ (radialExtendSphere f) (p.1 - p.2)) W :=
      ((contDiffOn_radialExtendSphere_one hf).continuousOn_fderiv_of_isOpen
        isClosed_singleton.isOpen_compl le_rfl).comp
        (continuous_fst.sub continuous_snd).continuousOn fun _ hp ↦ hp
    exact TauCeti.integrable_smul_of_continuousOn hg_int continuous_subtypeVal hcont_fd huW
  let L : StrongDual ℝ (Euc n) →L[ℝ] Euc n :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_def : gradient (mollifySphere f ε) u.1 = L (fderiv ℝ (mollifySphere f ε) u.1) := rfl
  rw [hgrad_def, (hasFDerivAt_mollifySphere hf hε hε8 u).fderiv, map_smul,
    ← L.integral_comp_comm hint_fd]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change L (smoothBump ε y.1 • fderiv ℝ (radialExtendSphere f) (u.1 - y.1)) = _
  rw [map_smul]; rfl

private lemma norm_mollify_avg_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc n → F} (hg : ContinuousOn g ({0}ᶜ : Set (Euc n))) {M : ℝ}
    (hbound : ∀ z ∈ annulusCompact n, ‖g z‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (u : Sph n) :
    ‖(∫ y : Euc n, smoothBump ε y)⁻¹ •
      ∫ y : Metric.closedBall (0 : Euc n) ε,
        smoothBump ε y.1 • g (u.1 - y.1) ∂(volume.comap Subtype.val)‖ ≤ M := by
  let B := Metric.closedBall (0 : Euc n) ε
  let μB : Measure B := volume.comap Subtype.val
  have hI_pos : 0 < ∫ y : Euc n, smoothBump ε y := integral_smoothBump_pos hε
  have hmem (y : B) : u.1 - y.1 ∈ annulusCompact n := by
    refine sub_mem_annulusCompact ?_ ?_ ?_
    · rw [norm_eq_of_mem_sphere u]; norm_num
    · rw [norm_eq_of_mem_sphere u]; norm_num
    · exact le_trans (mem_closedBall_zero_iff.mp y.2) hε8.le
  have hint_b : Integrable (fun y : B ↦ smoothBump ε y.1) μB :=
    (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
      measurableSet_closedBall).mp
      (contDiff_smoothBump.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc n) ε))
  have hint_norm : Integrable (fun y : B ↦ ‖smoothBump ε y.1 • g (u.1 - y.1)‖) μB := by
    have hcont_on : ContinuousOn (fun y : Euc n ↦ ‖smoothBump ε y • g (u.1 - y)‖)
        (Metric.closedBall (0 : Euc n) ε) := by
      refine (contDiff_smoothBump.continuous.continuousOn.smul ?_).norm
      exact hg.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
        annulusCompact_subset_compl_zero n (hmem ⟨y, hy⟩)
    exact (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
      measurableSet_closedBall).mp
      (hcont_on.integrableOn_compact (isCompact_closedBall (0 : Euc n) ε))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hI_pos.le)]
  have hle : ‖∫ y : B, smoothBump ε y.1 • g (u.1 - y.1) ∂μB‖ ≤
      M * ∫ y : Euc n, smoothBump ε y := by
    calc ‖∫ y : B, smoothBump ε y.1 • g (u.1 - y.1) ∂μB‖
        ≤ ∫ y : B, ‖smoothBump ε y.1 • g (u.1 - y.1)‖ ∂μB :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : B, M * smoothBump ε y.1 ∂μB := by
          refine integral_mono hint_norm (hint_b.const_mul M) fun y ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (smoothBump_nonneg ε y.1), mul_comm]
          exact mul_le_mul_of_nonneg_right (hbound _ (hmem y)) (smoothBump_nonneg ε y.1)
      _ = M * ∫ y : B, smoothBump ε y.1 ∂μB := integral_const_mul M _
      _ = M * ∫ y : Euc n, smoothBump ε y := by rw [integral_smoothBump_closedBall hε]
  calc (∫ y : Euc n, smoothBump ε y)⁻¹ * ‖∫ y : B, smoothBump ε y.1 • g (u.1 - y.1) ∂μB‖
      ≤ (∫ y : Euc n, smoothBump ε y)⁻¹ * (M * ∫ y : Euc n, smoothBump ε y) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hI_pos.le)
    _ = M := by field_simp [hI_pos.ne']

private lemma tendsto_mollify_avg {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Euc n → F} (hg : ContinuousOn g ({0}ᶜ : Set (Euc n))) (u : Sph n) :
    Tendsto (fun ε : ℝ ↦
      (∫ y : Euc n, smoothBump ε y)⁻¹ •
        ∫ y : Metric.closedBall (0 : Euc n) ε,
          smoothBump ε y.1 • g (u.1 - y.1) ∂(volume.comap Subtype.val))
      (𝓝[>] 0) (𝓝 (g u.1)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hca : ContinuousAt g u.1 :=
    hg.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds (sphere_val_ne_zero u))
  obtain ⟨ρ, hρ, hρ_bound⟩ := Metric.continuousAt_iff.mp hca (δ / 2) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 8) hρ)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε8 : ε < 1 / 8 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hερ : ε < ρ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  let B := Metric.closedBall (0 : Euc n) ε
  let μB : Measure B := volume.comap Subtype.val
  have hI_pos : 0 < ∫ y : Euc n, smoothBump ε y := integral_smoothBump_pos hε0
  have hint_b : Integrable (fun y : B ↦ smoothBump ε y.1) μB :=
    (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
      measurableSet_closedBall).mp
      (contDiff_smoothBump.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc n) ε))
  have hmem (y : B) : u.1 - y.1 ∈ annulusCompact n := by
    refine sub_mem_annulusCompact ?_ ?_ ?_
    · rw [norm_eq_of_mem_sphere u]; norm_num
    · rw [norm_eq_of_mem_sphere u]; norm_num
    · exact le_trans (mem_closedBall_zero_iff.mp y.2) hε8.le
  have hint_g : Integrable (fun y : B ↦ smoothBump ε y.1 • g (u.1 - y.1)) μB :=
    (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
      measurableSet_closedBall).mp
      ((contDiff_smoothBump.continuous.continuousOn.smul
        (hg.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
          annulusCompact_subset_compl_zero n (hmem ⟨y, hy⟩))).integrableOn_compact
        (isCompact_closedBall (0 : Euc n) ε))
  have hint_const : Integrable (fun y : B ↦ smoothBump ε y.1 • g u.1) μB :=
    hint_b.smul_const (g u.1)
  have hsub_eq :
      (∫ y : Euc n, smoothBump ε y)⁻¹ • (∫ y : B, smoothBump ε y.1 • g (u.1 - y.1) ∂μB) - g u.1 =
        (∫ y : Euc n, smoothBump ε y)⁻¹ •
          ∫ y : B, smoothBump ε y.1 • (g (u.1 - y.1) - g u.1) ∂μB := by
    have h1 : (∫ y : B, smoothBump ε y.1 • (g (u.1 - y.1) - g u.1) ∂μB) =
        (∫ y : B, smoothBump ε y.1 • g (u.1 - y.1) ∂μB) -
          (∫ y : Euc n, smoothBump ε y) • g u.1 := by
      simp_rw [smul_sub]
      rw [integral_sub hint_g hint_const, integral_smul_const, integral_smoothBump_closedBall hε0]
    rw [h1, smul_sub, smul_smul, inv_mul_cancel₀ hI_pos.ne', one_smul]
  rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hI_pos.le)]
  have hnorm_le : ‖∫ y : B, smoothBump ε y.1 • (g (u.1 - y.1) - g u.1) ∂μB‖ ≤
      (δ / 2) * ∫ y : Euc n, smoothBump ε y := by
    calc ‖∫ y : B, smoothBump ε y.1 • (g (u.1 - y.1) - g u.1) ∂μB‖
        ≤ ∫ y : B, ‖smoothBump ε y.1 • (g (u.1 - y.1) - g u.1)‖ ∂μB :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : B, (δ / 2) * smoothBump ε y.1 ∂μB := by
          refine integral_mono ((hint_g.sub hint_const).congr (.of_forall fun y ↦ by
            simp [smul_sub])).norm (hint_b.const_mul (δ / 2)) fun y ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (smoothBump_nonneg ε y.1), mul_comm]
          have hdist : dist (u.1 - y.1) u.1 < ρ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp y.2) hερ
          exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa [dist_eq_norm] using hρ_bound hdist))
            (smoothBump_nonneg ε y.1)
      _ = (δ / 2) * ∫ y : B, smoothBump ε y.1 ∂μB := integral_const_mul (δ / 2) _
      _ = (δ / 2) * ∫ y : Euc n, smoothBump ε y := by rw [integral_smoothBump_closedBall hε0]
  calc (∫ y : Euc n, smoothBump ε y)⁻¹ *
          ‖∫ y : B, smoothBump ε y.1 • (g (u.1 - y.1) - g u.1) ∂μB‖
      ≤ (∫ y : Euc n, smoothBump ε y)⁻¹ * ((δ / 2) * ∫ y : Euc n, smoothBump ε y) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hI_pos.le)
    _ = δ / 2 := by field_simp [hI_pos.ne']
    _ < δ := half_lt_self hδ

private lemma prod_le_pow_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfC a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfC i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hC

private lemma abs_newtonTensor_tangentialHessian_le {n k : ℕ} (hk1 : 1 ≤ k)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) {CT : ℝ} (hCT0 : 0 ≤ CT)
    (hCT : ∀ u : Sph n, LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) ≤ CT)
    (u : Sph n) (w : (ℝ ∙ u.1)ᗮ) :
    |⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1) w, w⟫_ℝ| ≤
      (n.choose (k - 1) : ℝ) * CT ^ (k - 1) * ‖w‖ ^ 2 := by
  cases k with
  | zero => omega
  | succ k' =>
    have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
    have hsym := tangentialHessian_isSymmetric hK2 (sphere_val_ne_zero u)
    have hdim := finrank_orth_sphere_succ n u
    let b := hsym.eigenvectorBasis hdim
    let lam := hsym.eigenvalues hdim
    have hlam_pos (j : Fin n) : 0 < lam j := by
      have hpos := (isC2Plus_iff.mp hK).2 u (b j) (b.orthonormal.ne_zero j)
      rw [← coe_tangentialHessian_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
          (sphere_val_ne_zero u) (b j), ← Submodule.coe_inner,
        hsym.apply_eigenvectorBasis hdim j, real_inner_smul_left, real_inner_self_eq_norm_sq,
        b.orthonormal.1 j, one_pow, mul_one] at hpos
      exact hpos
    have hlam_le (j : Fin n) : lam j ≤ CT := by
      have hsum : ∑ i : Fin n, lam i =
          LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) := by
        rw [LinearMap.elemSymm_one, LinearMap.trace_eq_sum_inner _ b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsym.apply_eigenvectorBasis hdim i, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, one_pow, mul_one]
        rfl
      have hle_sum : lam j ≤ ∑ i : Fin n, lam i :=
        Finset.single_le_sum (fun i _ ↦ (hlam_pos i).le) (Finset.mem_univ j)
      linarith [hCT u]
    let S := LinearMap.newtonTensor (k' + 1) (tangentialHessian K.innerSupportFun u.1)
    have hSw : S w = ∑ i : Fin n,
        (⟪b i, w⟫_ℝ * ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) • b i := by
      conv_lhs => rw [← b.sum_repr' w, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.newtonTensor_apply_of_orthonormalBasis b
          (fun j ↦ hsym.apply_eigenvectorBasis hdim j) (Nat.succ_pos k') i,
        Nat.succ_sub_one, smul_smul]
      rfl
    have hcoeff_nn (i : Fin n) :
        0 ≤ ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j :=
      Finset.sum_nonneg fun I _ ↦ Finset.prod_nonneg fun j _ ↦ (hlam_pos j).le
    have hcoeff_le (i : Fin n) :
        ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j ≤
          (n.choose k' : ℝ) * CT ^ k' := by
      calc ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j
          ≤ ∑ _I ∈ (Finset.univ.erase i).powersetCard k', CT ^ k' := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hle := prod_le_pow_of_nonneg I hCT0 (fun j _ ↦ (hlam_pos j).le)
              (fun j _ ↦ hlam_le j)
            rwa [(Finset.mem_powersetCard.mp hI).2] at hle
        _ = (((Finset.univ.erase i).card.choose k' : ℕ) : ℝ) * CT ^ k' := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ (n.choose k' : ℝ) * CT ^ k' := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hCT0 k')
            exact_mod_cast Nat.choose_le_choose k' (by simp)
    have hquad : ⟪S w, w⟫_ℝ = ∑ i : Fin n,
        (∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) * ⟪b i, w⟫_ℝ ^ 2 := by
      rw [hSw, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]; ring
    rw [Nat.add_sub_cancel, show ⟪S w, w⟫_ℝ = _ from hquad,
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcoeff_nn i) (sq_nonneg _))]
    calc ∑ i : Fin n,
            (∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j) * ⟪b i, w⟫_ℝ ^ 2
        ≤ ∑ i : Fin n, ((n.choose k' : ℝ) * CT ^ k') * ⟪b i, w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoeff_le i) (sq_nonneg _)
      _ = ((n.choose k' : ℝ) * CT ^ k') * ∑ i : Fin n, ⟪b i, w⟫_ℝ ^ 2 := by rw [← Finset.mul_sum]
      _ = ((n.choose k' : ℝ) * CT ^ k') * ‖w‖ ^ 2 := by
          congr 1; simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right w

private lemma continuous_mollifySphere_newtonTensor_integrand {n : ℕ} (k : ℕ)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    Continuous (fun u : Sph n ↦ K.innerSupportFun u.1 ^ 2 *
      ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1)
          (TauCeti.sphereTangentEquiv (n := n) u
            (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u)),
        TauCeti.sphereTangentEquiv (n := n) u
          (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u)⟫_ℝ) := by
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
  have hK_cont : Continuous (fun u : Sph n ↦ K.innerSupportFun u.1) :=
    hK2.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hfr_c1 : ContDiffOn ℝ 1 (radialExtendSphere f) ({0}ᶜ : Set (Euc n)) :=
    contDiffOn_radialExtendSphere_one hf
  have hgrad_cont : ContinuousOn (gradient (radialExtendSphere f)) ({0}ᶜ : Set (Euc n)) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      (hfr_c1.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
  have hcont_mg : Continuous (fun u : Sph n ↦ gradient (mollifySphere f ε) u.1) := by
    let B := Metric.closedBall (0 : Euc n) ε
    have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) ε)
    let μB : Measure B := volume.comap Subtype.val
    have hg_int : Integrable (fun y : B ↦ smoothBump ε y.1) μB :=
      (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure (Euc n)))
        measurableSet_closedBall).mp
        (contDiff_smoothBump.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Euc n) ε))
    let W : Set (Euc n × Euc n) := {p : Euc n × Euc n | p.1 - p.2 ≠ 0}
    have hW_open : IsOpen W :=
      isClosed_singleton.isOpen_compl.preimage (continuous_fst.sub continuous_snd)
    have hF_cont : ContinuousOn (fun p : Euc n × Euc n ↦
        gradient (radialExtendSphere f) (p.1 - p.2)) W :=
      hgrad_cont.comp (continuous_fst.sub continuous_snd).continuousOn fun _ hp ↦ hp
    have hcont_int0 : Continuous (fun u : Sph n ↦
        ∫ y : B, smoothBump ε y.1 • gradient (radialExtendSphere f) (u.1 - y.1) ∂μB) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (TauCeti.continuousAt_integral_smul_of_continuousOn hg_int
          continuous_subtypeVal hW_open hF_cont (x₀ := u.1) fun y ↦
            annulusCompact_subset_compl_zero n (sub_mem_annulusCompact
              (by rw [norm_eq_of_mem_sphere u]; norm_num)
              (by rw [norm_eq_of_mem_sphere u]; norm_num)
              (le_trans (mem_closedBall_zero_iff.mp y.2) hε8.le))).comp
          continuous_subtypeVal.continuousAt
    exact (hcont_int0.const_smul (∫ y : Euc n, smoothBump ε y)⁻¹).congr fun u ↦
      (gradient_mollifySphere_eq hf hε hε8 u).symm
  have hgradε_cont : Continuous (fun u : Sph n ↦
      (TauCeti.sphereTangentEquiv (n := n) u
        (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u) : Euc n)) := by
    refine (hcont_mg.sub ((continuous_subtypeVal.inner (𝕜 := ℝ) hcont_mg).smul
      continuous_subtypeVal)).congr fun u ↦ ?_
    symm
    have hcomp : (fun v : Sph n ↦ mollifySphere f ε v.1) = mollifySphere f ε ∘ Subtype.val := rfl
    rw [hcomp, sphereTangentEquiv_mgradient_comp_coe (hasFDerivAt_mollifySphere hf hε hε8 u).differentiableAt,
      Submodule.coe_orthogonalProjectionOnto_apply, starProjection_orth_span_sphere]
    rfl
  let amb : ℕ → Sph n → Euc n → Euc n := Nat.rec (fun _ _ ↦ 0) fun r rec u z ↦
    LinearMap.elemSymm r (tangentialHessian K.innerSupportFun u.1) • z -
      fderiv ℝ (gradient K.innerSupportFun) u.1 (rec u z)
  have hamb_eq : ∀ r (u : Sph n) (w : (ℝ ∙ u.1)ᗮ),
      ((LinearMap.newtonTensor r (tangentialHessian K.innerSupportFun u.1) w : (ℝ ∙ u.1)ᗮ) :
        Euc n) = amb r u w.1 := by
    intro r; induction r with
    | zero => intro _ _; simp [amb]
    | succ r ih =>
      intro u w
      rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_smul,
        coe_tangentialHessian_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
          (sphere_val_ne_zero u), ih u w]
  have hamb_cont : ∀ r, Continuous (fun u : Sph n ↦
      amb r u (TauCeti.sphereTangentEquiv (n := n) u
        (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u) : Euc n)) := by
    intro r; induction r with
    | zero => exact continuous_const
    | succ r ih =>
      have hel : Continuous (fun u : Sph n ↦
          LinearMap.elemSymm r (tangentialHessian K.innerSupportFun u.1)) := by
        by_cases hr : r ≤ n
        · exact continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 n) hr hK
        · have hlt : n < r := Nat.lt_of_not_ge hr
          refine continuous_const.congr fun u ↦ (LinearMap.elemSymm_of_gt ?_ _).symm
          rw [finrank_orth_sphere_succ]; exact hlt
      have hfd : Continuous (fun u : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) u.1) :=
        (continuousOn_fderiv_gradient hK2).comp_continuous continuous_subtypeVal sphere_val_ne_zero
      exact (hel.smul hgradε_cont).sub (hfd.clm_apply ih)
  exact (hK_cont.pow 2).mul (((hamb_cont k).inner (𝕜 := ℝ) hgradε_cont).congr fun u ↦ by
    rw [Submodule.coe_inner, hamb_eq k u])

private lemma tendsto_integral_newtonTensor_mollifySphere {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    Tendsto (fun ε : ℝ ↦ ∫ u : Sph n, K.innerSupportFun u.1 ^ 2 *
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1)
            (TauCeti.sphereTangentEquiv (n := n) u
              (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u)),
          TauCeti.sphereTangentEquiv (n := n) u
            (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u)⟫_ℝ
        ∂(volume : Measure (Euc n)).toSphere)
      (𝓝[>] 0)
      (𝓝 (∫ u : Sph n, K.innerSupportFun u.1 ^ 2 *
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1)
            (TauCeti.sphereTangentEquiv (n := n) u (TauCeti.Manifold.mgradient (𝓡 n) f u)),
          TauCeti.sphereTangentEquiv (n := n) u (TauCeti.Manifold.mgradient (𝓡 n) f u)⟫_ℝ
        ∂(volume : Measure (Euc n)).toSphere)) := by
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
  have hK_cont : Continuous (fun u : Sph n ↦ K.innerSupportFun u.1) :=
    hK2.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hfr_c1 : ContDiffOn ℝ 1 (radialExtendSphere f) ({0}ᶜ : Set (Euc n)) :=
    contDiffOn_radialExtendSphere_one hf
  have hgrad_cont : ContinuousOn (gradient (radialExtendSphere f)) ({0}ᶜ : Set (Euc n)) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      (hfr_c1.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
  obtain ⟨Cg, hCg⟩ := (isCompact_annulusCompact n).exists_bound_of_continuousOn
    (hgrad_cont.mono (annulusCompact_subset_compl_zero n))
  obtain ⟨Ch, hCh⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hT_cont : Continuous (fun u : Sph n ↦
      LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1)) :=
    continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 n) hn hK
  obtain ⟨CT, hCT⟩ := isCompact_univ.exists_bound_of_continuousOn hT_cont.continuousOn
  have hCT0 : 0 ≤ CT := le_trans (norm_nonneg _) (hCT (northPole n) (mem_univ _))
  have hCT_le (u : Sph n) :
      LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun u.1) ≤ CT :=
    le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hCT u (mem_univ u))
  have hmgrad_eq (ε : ℝ) (hε : 0 < ε) (hε8 : ε < 1 / 8) (u : Sph n) :
      TauCeti.sphereTangentEquiv (n := n) u
          (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u) =
        (ℝ ∙ u.1)ᗮ.orthogonalProjectionOnto (gradient (mollifySphere f ε) u.1) := by
    have hcomp : (fun v : Sph n ↦ mollifySphere f ε v.1) = mollifySphere f ε ∘ Subtype.val := rfl
    rw [hcomp]
    exact sphereTangentEquiv_mgradient_comp_coe (hasFDerivAt_mollifySphere hf hε hε8 u).differentiableAt
  have hmgrad_f (u : Sph n) :
      TauCeti.sphereTangentEquiv (n := n) u (TauCeti.Manifold.mgradient (𝓡 n) f u) =
        (ℝ ∙ u.1)ᗮ.orthogonalProjectionOnto (gradient (radialExtendSphere f) u.1) := by
    have hd : DifferentiableAt ℝ (radialExtendSphere f) u.1 :=
      (hfr_c1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (sphere_val_ne_zero u))).differentiableAt one_ne_zero
    have hcomp : radialExtendSphere f ∘ Subtype.val = f := funext (radialExtendSphere_coe f)
    conv_lhs => rw [← hcomp]
    exact sphereTangentEquiv_mgradient_comp_coe hd
  have hmg_le (ε : ℝ) (hε : 0 < ε) (hε8 : ε < 1 / 8) (u : Sph n) :
      ‖TauCeti.sphereTangentEquiv (n := n) u
        (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u)‖ ≤ Cg := by
    rw [hmgrad_eq ε hε hε8 u, gradient_mollifySphere_eq hf hε hε8 u]
    have hproj_le (v : Euc n) : ‖(ℝ ∙ u.1)ᗮ.orthogonalProjectionOnto v‖ ≤ ‖v‖ := by
      have hsq : ‖(ℝ ∙ u.1)ᗮ.orthogonalProjectionOnto v‖ ^ 2 + ⟪u.1, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
        rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply,
          starProjection_orth_span_sphere, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere u, mul_one, sq_abs, real_inner_smul_right, real_inner_comm v u.1]
        ring
      nlinarith [sq_nonneg ⟪u.1, v⟫_ℝ, norm_nonneg ((ℝ ∙ u.1)ᗮ.orthogonalProjectionOnto v),
        norm_nonneg v]
    exact (hproj_le _).trans (norm_mollify_avg_le hgrad_cont hCg hε hε8 u)
  have hmg_lim (u : Sph n) :
      Tendsto (fun ε : ℝ ↦ TauCeti.sphereTangentEquiv (n := n) u
          (TauCeti.Manifold.mgradient (𝓡 n) (fun v : Sph n ↦ mollifySphere f ε v.1) u))
        (𝓝[>] 0)
        (𝓝 (TauCeti.sphereTangentEquiv (n := n) u (TauCeti.Manifold.mgradient (𝓡 n) f u))) := by
    rw [hmgrad_f u]
    have h1 := ((ℝ ∙ u.1)ᗮ.orthogonalProjectionOnto.continuous.tendsto _).comp
      (tendsto_mollify_avg hgrad_cont u)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
    rw [hmgrad_eq ε hε.1 hε.2 u, gradient_mollifySphere_eq hf hε.1 hε.2 u]
    rfl
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : Sph n ↦ Ch ^ 2 * ((n.choose (k - 1) : ℝ) * CT ^ (k - 1) * Cg ^ 2))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
    exact (continuous_mollifySphere_newtonTensor_integrand k hK hf hε.1 hε.2).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using hCh u (mem_univ u)) 2) ?_ (abs_nonneg _) (sq_nonneg Ch)
    exact (abs_newtonTensor_tangentialHessian_le hk1 hK hCT0 hCT_le u _).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hmg_le ε hε.1 hε.2 u) 2) (by positivity))
  · refine ae_of_all _ fun u ↦ ?_
    have hlin : Continuous (fun w : (ℝ ∙ u.1)ᗮ ↦
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1) w, w⟫_ℝ) :=
      ((LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1)).continuous_of_finiteDimensional).inner
        (𝕜 := ℝ) continuous_id
    exact ((hlin.tendsto _).comp (hmg_lim u)).const_mul (K.innerSupportFun u.1 ^ 2)

/-- **Weighted Curvature Poincaré Inequality for `C¹` test functions**:
extends `ConvexBody.weighted_poincare_sub_le` from `C²(S^n)` to `C¹(S^n)` via Euclidean
mollification of the 0-homogeneous radial extension. -/
theorem weighted_poincare_sub_le_of_contMDiff_one {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {K : ConvexBody (Euc n)} (hK : K.IsC2Plus)
    {f : Sph n → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f) :
    (∫ u : Sph n, K.innerSupportFun u.1 *
        LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1)
        ∂(volume : Measure (Euc n)).toSphere) *
      ((k : ℝ) * (∫ u : Sph n, f u ^ 2 * K.innerSupportFun u.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1)
          ∂(volume : Measure (Euc n)).toSphere) -
        ∫ u : Sph n, K.innerSupportFun u.1 ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun u.1)
              (TauCeti.sphereTangentEquiv (n := n) u (TauCeti.Manifold.mgradient (𝓡 n) f u)),
            TauCeti.sphereTangentEquiv (n := n) u (TauCeti.Manifold.mgradient (𝓡 n) f u)⟫_ℝ
          ∂(volume : Measure (Euc n)).toSphere) ≤
      (k : ℝ) * (∫ u : Sph n, f u * K.innerSupportFun u.1 *
        LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1)
        ∂(volume : Measure (Euc n)).toSphere) ^ 2 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
  have hK_cont : Continuous (fun u : Sph n ↦ K.innerSupportFun u.1) :=
    hK2.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hσk_cont : Continuous (fun u : Sph n ↦
      LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1)) :=
    continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 n) hkn hK
  have hfr_c1 : ContDiffOn ℝ 1 (radialExtendSphere f) ({0}ᶜ : Set (Euc n)) :=
    contDiffOn_radialExtendSphere_one hf
  obtain ⟨Cf, hCf⟩ := (isCompact_annulusCompact n).exists_bound_of_continuousOn
    (hfr_c1.continuousOn.mono (annulusCompact_subset_compl_zero n))
  obtain ⟨Ch, hCh⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  obtain ⟨Cs, hCs⟩ := isCompact_univ.exists_bound_of_continuousOn hσk_cont.continuousOn
  have hA_ne : (annulusCompact n).Nonempty := ⟨(northPole n).1, by
    change (1 / 2 : ℝ) ≤ ‖(northPole n).1‖ ∧ ‖(northPole n).1‖ ≤ (3 / 2 : ℝ)
    rw [norm_eq_of_mem_sphere]; norm_num⟩
  have hCf0 : 0 ≤ Cf := le_trans (norm_nonneg _) (hCf _ hA_ne.some_mem)
  have hCh0 : 0 ≤ Ch := le_trans (norm_nonneg _) (hCh (northPole n) (mem_univ _))
  have hfε_le (ε : ℝ) (hε : 0 < ε) (hε8 : ε < 1 / 8) (u : Sph n) : |mollifySphere f ε u.1| ≤ Cf := by
    have h1 := norm_mollify_avg_le hfr_c1.continuousOn hCf hε hε8 u
    simpa [mollifySphere_eq_closedBall f hε u.1, smul_eq_mul, Real.norm_eq_abs] using h1
  have hfε_lim (u : Sph n) : Tendsto (fun ε : ℝ ↦ mollifySphere f ε u.1) (𝓝[>] 0) (𝓝 (f u)) := by
    have h1 := tendsto_mollify_avg hfr_c1.continuousOn u
    rw [radialExtendSphere_coe] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [mollifySphere_eq_closedBall f hε u.1, smul_eq_mul]
  have hlim_mean :
      Tendsto (fun ε : ℝ ↦ ∫ u : Sph n, mollifySphere f ε u.1 * K.innerSupportFun u.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1) ∂σ)
        (𝓝[>] 0)
        (𝓝 (∫ u : Sph n, f u * K.innerSupportFun u.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1) ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Sph n ↦ Cf * Ch * Cs)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
      exact (((contMDiff_mollifySphere_two hf hε.1 hε.2).continuous.mul hK_cont).mul
        hσk_cont).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
      refine ae_of_all _ fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hfε_le ε hε.1 hε.2 u)
          (by simpa [Real.norm_eq_abs] using hCh u (mem_univ u)) (abs_nonneg _) hCf0)
        (by simpa [Real.norm_eq_abs] using hCs u (mem_univ u)) (abs_nonneg _) (mul_nonneg hCf0 hCh0)
    · refine ae_of_all _ fun u ↦ ?_
      exact ((hfε_lim u).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hlim_sq :
      Tendsto (fun ε : ℝ ↦ ∫ u : Sph n, mollifySphere f ε u.1 ^ 2 * K.innerSupportFun u.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1) ∂σ)
        (𝓝[>] 0)
        (𝓝 (∫ u : Sph n, f u ^ 2 * K.innerSupportFun u.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1) ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : Sph n ↦ Cf ^ 2 * Ch * Cs)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
      exact ((((contMDiff_mollifySphere_two hf hε.1 hε.2).continuous.pow 2).mul hK_cont).mul
        hσk_cont).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
      refine ae_of_all _ fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hfε_le ε hε.1 hε.2 u) 2)
          (by simpa [Real.norm_eq_abs] using hCh u (mem_univ u)) (abs_nonneg _) (sq_nonneg Cf))
        (by simpa [Real.norm_eq_abs] using hCs u (mem_univ u)) (abs_nonneg _)
        (mul_nonneg (sq_nonneg Cf) hCh0)
    · refine ae_of_all _ fun u ↦ ?_
      exact (((hfε_lim u).pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds
  have hlim_grad := tendsto_integral_newtonTensor_mollifySphere hn hk1 hK hf
  have hL := ((hlim_sq.const_mul (k : ℝ)).sub hlim_grad).const_mul
    (∫ u : Sph n, K.innerSupportFun u.1 *
      LinearMap.elemSymm k (tangentialHessian K.innerSupportFun u.1) ∂σ)
  have hR := (hlim_mean.pow 2).const_mul (k : ℝ)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
  exact ConvexBody.weighted_poincare_sub_le hn hk1 hkn hK (contMDiff_mollifySphere_two hf hε.1 hε.2)

end MollifyPoincare

/-! ### Section 2: Lemma 3.1 for `C²_+` convex bodies (without `C³`) -/

section MagicC2Plus

private lemma sum_inner_basisFun_sq {n : ℕ} (u : Euc n) :
    ∑ ℓ : Fin (n + 1), ⟪u, EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  calc ∑ ℓ : Fin (n + 1), ⟪u, e ℓ⟫_ℝ ^ 2
      = ∑ ℓ : Fin (n + 1), ⟪e ℓ, u⟫_ℝ * ⟪e ℓ, u⟫_ℝ :=
        Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm, sq]
    _ = ⟪∑ ℓ : Fin (n + 1), ⟪e ℓ, u⟫_ℝ • e ℓ, u⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    _ = ‖u‖ ^ 2 := by rw [e.sum_repr' u, real_inner_self_eq_norm_sq]

private lemma sum_orthogonalProjection_trace_of_isSymmetric {n : ℕ} (x : Sph n)
    {M : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ} (hM : M.IsSymmetric) :
    ∑ ℓ : Fin (n + 1),
        ⟪M ((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ)),
          (ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ℓ)⟫_ℝ =
      LinearMap.trace ℝ (ℝ ∙ x.1)ᗮ M := by
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.1)ᗮ
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let b := hM.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  let μ := hM.eigenvalues (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  have hproj_inner (w : W) (z : Euc n) : ⟪w, W.orthogonalProjectionOnto z⟫_ℝ = ⟪w.1, z⟫_ℝ := by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_orth_span_sphere, inner_sub_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, mul_zero, sub_zero]
  have hquad (p : W) : ⟪M p, p⟫_ℝ = ∑ i, μ i * ⟪b i, p⟫_ℝ ^ 2 := by
    have hMp : M p = ∑ i, ⟪b i, p⟫_ℝ • M (b i) := by
      conv_lhs => rw [← b.sum_repr' p, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul M _ _
    rw [hMp, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.apply_eigenvectorBasis rfl i, real_inner_smul_left, real_inner_smul_left]
    dsimp only [RCLike.ofReal_real_eq_id, id_eq, μ]; ring
  change ∑ ℓ : Fin (n + 1),
      ⟪M (W.orthogonalProjectionOnto (e ℓ)), W.orthogonalProjectionOnto (e ℓ)⟫_ℝ =
    LinearMap.trace ℝ W M
  simp_rw [hquad, hproj_inner]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ ℓ : Fin (n + 1), μ i * ⟪(b i).1, e ℓ⟫_ℝ ^ 2
      = ∑ i, μ i * (∑ ℓ : Fin (n + 1), ⟪(b i).1, e ℓ⟫_ℝ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i, μ i := Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_inner_basisFun_sq, Submodule.norm_coe, b.orthonormal.1 i, one_pow, mul_one]
    _ = LinearMap.trace ℝ W M := by
        rw [LinearMap.trace_eq_sum_inner M b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM.apply_eigenvectorBasis rfl i, real_inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i]
        dsimp only [RCLike.ofReal_real_eq_id, id_eq, μ]; ring

private lemma sphereTangentEquiv_mgradient_inner_gradient_eq {n : ℕ}
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (v : Euc n) (x : Sph n) :
    TauCeti.sphereTangentEquiv (n := n) x
        (TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, v⟫_ℝ) x) =
      tangentialHessian K.innerSupportFun x.1 ((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto v) := by
  have hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
  let F : Euc n → ℝ := fun z ↦ ⟪gradient K.innerSupportFun z, v⟫_ℝ
  have hgrad_diff : DifferentiableAt ℝ (gradient K.innerSupportFun) x.1 :=
    differentiableAt_gradient_of_contDiffOn hK2 (sphere_val_ne_zero x)
  have hF_fd : HasFDerivAt F ((innerSL ℝ v).comp (fderiv ℝ (gradient K.innerSupportFun) x.1)) x.1 := by
    have h1 := (innerSL ℝ v).hasFDerivAt.comp x.1 hgrad_diff.hasFDerivAt
    exact h1.congr_of_eventuallyEq (.of_forall fun z ↦ real_inner_comm _ _)
  have hT_sym := tangentialHessian_isSymmetric hK2 (sphere_val_ne_zero x)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hcomp : (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, v⟫_ℝ) = F ∘ Subtype.val := rfl
  rw [hcomp, sphereTangentEquiv_mgradient_comp_coe hF_fd.differentiableAt,
    Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.inner_starProjection_left_eq_right,
    (ℝ ∙ x.1)ᗮ.starProjection_eq_self_iff.mpr w.2,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient, hF_fd.fderiv,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ← coe_tangentialHessian_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
      (sphere_val_ne_zero x) w,
    ← (ℝ ∙ x.1)ᗮ.starProjection_eq_self_iff.mpr
      (tangentialHessian K.innerSupportFun x.1 w).2,
    ← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.coe_orthogonalProjectionOnto_apply, ← Submodule.coe_inner,
    hT_sym ((ℝ ∙ x.1)ᗮ.orthogonalProjectionOnto v) w]

private lemma sum_newtonTensor_mgradient_inner_gradient_eq {n : ℕ}
    {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) (k : ℕ) (x : Sph n) :
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    ∑ ℓ : Fin (n + 1),
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)),
          TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n)
            (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)⟫_ℝ =
      LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun x.1) *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) -
        ((k + 1 : ℕ) : ℝ) *
          LinearMap.elemSymm (k + 1) (tangentialHessian K.innerSupportFun x.1) := by
  intro e
  let W : Submodule ℝ (Euc n) := (ℝ ∙ x.1)ᗮ
  let T : W →ₗ[ℝ] W := tangentialHessian K.innerSupportFun x.1
  let S_k : W →ₗ[ℝ] W := LinearMap.newtonTensor k T
  have hT : T.IsSymmetric :=
    tangentialHessian_isSymmetric (isC2Plus_iff.mp hK).1 (sphere_val_ne_zero x)
  have hSk : S_k.IsSymmetric := hT.newtonTensor k
  let M : W →ₗ[ℝ] W := T ∘ₗ (S_k ∘ₗ T)
  have hM_sym : M.IsSymmetric := fun u v ↦ by
    change ⟪T (S_k (T u)), v⟫_ℝ = ⟪u, T (S_k (T v))⟫_ℝ
    rw [hT (S_k (T u)) v, hSk (T u) (T v), hT u (S_k (T v))]
  have hrew :
      (∑ ℓ : Fin (n + 1),
          ⟪S_k (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)),
            TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n)
              (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)⟫_ℝ) =
        ∑ ℓ : Fin (n + 1),
          ⟪M (W.orthogonalProjectionOnto (e ℓ)), W.orthogonalProjectionOnto (e ℓ)⟫_ℝ :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [sphereTangentEquiv_mgradient_inner_gradient_eq hK (e ℓ) x]
      exact (hT (S_k (T (W.orthogonalProjectionOnto (e ℓ))))
        (W.orthogonalProjectionOnto (e ℓ))).symm
  have hM_eq : M = T ∘ₗ T ∘ₗ S_k := LinearMap.ext fun u ↦
    congrArg T (DFunLike.congr_fun (LinearMap.commute_newtonTensor k T).symm u)
  change (∑ ℓ : Fin (n + 1),
      ⟪S_k (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)),
        TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n)
          (fun y : Sph n ↦ ⟪gradient K.innerSupportFun y.1, e ℓ⟫_ℝ) x)⟫_ℝ) = _
  rw [hrew, sum_orthogonalProjection_trace_of_isSymmetric x hM_sym, hM_eq,
    hT.trace_sq_comp_newtonTensor k]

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

/-- **Lemma 3.1 (Cleared polynomial form for `C²_+` convex bodies, with NO `C³` hypothesis)**:
for `1 ≤ n`, `1 ≤ k ≤ n`, and any `C²_+` convex body `K`,
`((∫ h σ_k) * (k ∫ ‖Dh‖² h σ_k - ∫ h² (σ_1 σ_k - (k + 1) σ_{k+1}))) ≤ k ‖∫ (h σ_k) • Dh‖²`. -/
theorem magic_sigma_k_ineq_cleared_of_isC2Plus {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) {K : ConvexBody (Euc n)} (hK : K.IsC2Plus) :
    (∫ x : Sph n, K.innerSupportFun x.1 *
        LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)
        ∂(volume : Measure (Euc n)).toSphere) *
      ((k : ℝ) * (∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
          (K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1))
          ∂(volume : Measure (Euc n)).toSphere) -
        ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          (LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun x.1) *
              LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) -
            ((k + 1 : ℕ) : ℝ) *
              LinearMap.elemSymm (k + 1) (tangentialHessian K.innerSupportFun x.1))
          ∂(volume : Measure (Euc n)).toSphere) ≤
      (k : ℝ) * ‖∫ x : Sph n,
        (K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) •
          gradient K.innerSupportFun x.1
        ∂(volume : Measure (Euc n)).toSphere‖ ^ 2 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let hK2 : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set (Euc n)) := (isC2Plus_iff.mp hK).1
  let hK_cont : Continuous (fun x : Sph n ↦ K.innerSupportFun x.1) :=
    hK2.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  let hgrad_cont : Continuous (fun x : Sph n ↦ gradient K.innerSupportFun x.1) :=
    (contDiffOn_gradient_of_contDiffOn (m := 1) hK2).continuousOn.comp_continuous
      continuous_subtypeVal sphere_val_ne_zero
  let hσk_cont : Continuous (fun x : Sph n ↦
      LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) :=
    continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 n) hkn hK
  let g (ℓ : Fin (n + 1)) (x : Sph n) : ℝ := ⟪gradient K.innerSupportFun x.1, e ℓ⟫_ℝ
  have hg_c1 (ℓ : Fin (n + 1)) : ContMDiff (𝓡 n) 𝓘(ℝ) 1 (g ℓ) := by
    have hcd : ContDiffOn ℝ 1 (fun z : Euc n ↦ ⟪gradient K.innerSupportFun z, e ℓ⟫_ℝ)
        ({0}ᶜ : Set (Euc n)) := by
      have h1 := (innerSL ℝ (e ℓ)).contDiff.comp_contDiffOn
        (contDiffOn_gradient_of_contDiffOn (m := 1) hK2)
      exact h1.congr fun z _ ↦ real_inner_comm _ _
    exact contMDiff_comp_coe_sphere_of_contDiffOn hcd
  have hsum_ineq :
      ∑ ℓ : Fin (n + 1),
        (∫ x : Sph n, K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) ∂σ) *
          ((k : ℝ) * (∫ x : Sph n, g ℓ x ^ 2 * K.innerSupportFun x.1 *
              LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) ∂σ) -
            ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
              ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
                  (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)),
                TauCeti.sphereTangentEquiv (n := n) x
                  (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)⟫_ℝ ∂σ) ≤
        ∑ ℓ : Fin (n + 1), (k : ℝ) * (∫ x : Sph n, g ℓ x * K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) ∂σ) ^ 2 :=
    Finset.sum_le_sum fun ℓ _ ↦ weighted_poincare_sub_le_of_contMDiff_one hn hk1 hkn hK (hg_c1 ℓ)
  have hR_eq :
      (∑ ℓ : Fin (n + 1), (k : ℝ) * (∫ x : Sph n, g ℓ x * K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) ∂σ) ^ 2) =
        (k : ℝ) * ‖∫ x : Sph n, (K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) •
            gradient K.innerSupportFun x.1 ∂σ‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    have hint : Integrable (fun x : Sph n ↦
        (K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) •
          gradient K.innerSupportFun x.1) σ :=
      integrable_of_continuous_toSphere ((hK_cont.mul hσk_cont).smul hgrad_cont)
    calc ∑ ℓ : Fin (n + 1), (∫ x : Sph n, g ℓ x * K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) ∂σ) ^ 2
        = ∑ ℓ : Fin (n + 1), ⟪∫ x : Sph n, (K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) •
            gradient K.innerSupportFun x.1 ∂σ, e ℓ⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg (· ^ 2) ?_
          rw [real_inner_comm]
          refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
            ((innerSL ℝ (e ℓ)).integral_comp_comm hint)
          change g ℓ x * K.innerSupportFun x.1 * _ = ⟪e ℓ, _ • gradient K.innerSupportFun x.1⟫_ℝ
          rw [real_inner_smul_right, real_inner_comm]; dsimp only [g]; ring
      _ = ‖∫ x : Sph n, (K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) •
            gradient K.innerSupportFun x.1 ∂σ‖ ^ 2 := sum_inner_basisFun_sq _
  have hsq_eq :
      (∑ ℓ : Fin (n + 1), ∫ x : Sph n, g ℓ x ^ 2 * K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) ∂σ) =
        ∫ x : Sph n, ‖gradient K.innerSupportFun x.1‖ ^ 2 *
          (K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) ∂σ := by
    have hint_sq (ℓ : Fin (n + 1)) :
        Integrable (fun x : Sph n ↦ g ℓ x ^ 2 * K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) σ :=
      integrable_of_continuous_toSphere
        ((((hgrad_cont.inner (𝕜 := ℝ) continuous_const).pow 2).mul hK_cont).mul hσk_cont)
    rw [← integral_finset_sum_real σ Finset.univ (fun ℓ _ ↦ hint_sq ℓ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hmul : (∑ ℓ : Fin (n + 1), g ℓ x ^ 2 * K.innerSupportFun x.1 *
          LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) =
        (∑ ℓ : Fin (n + 1), g ℓ x ^ 2) *
          (K.innerSupportFun x.1 *
            LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, sum_inner_basisFun_sq]
  have hgrad_int (ℓ : Fin (n + 1)) :
      Integrable (fun x : Sph n ↦ K.innerSupportFun x.1 ^ 2 *
        ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
            (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)),
          TauCeti.sphereTangentEquiv (n := n) x
            (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)⟫_ℝ) σ := by
    let amb : ℕ → Sph n → Euc n → Euc n := Nat.rec (fun _ _ ↦ 0) fun r rec u z ↦
      LinearMap.elemSymm r (tangentialHessian K.innerSupportFun u.1) • z -
        fderiv ℝ (gradient K.innerSupportFun) u.1 (rec u z)
    have hamb_eq : ∀ r (u : Sph n) (w : (ℝ ∙ u.1)ᗮ),
        ((LinearMap.newtonTensor r (tangentialHessian K.innerSupportFun u.1) w : (ℝ ∙ u.1)ᗮ) :
          Euc n) = amb r u w.1 := by
      intro r; induction r with
      | zero => intro _ _; simp [amb]
      | succ r ih =>
        intro u w
        rw [LinearMap.newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_smul,
          coe_tangentialHessian_eq hK2 (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc)
            (sphere_val_ne_zero u), ih u w]
    have hfd_cont : Continuous (fun u : Sph n ↦ fderiv ℝ (gradient K.innerSupportFun) u.1) :=
      (continuousOn_fderiv_gradient hK2).comp_continuous continuous_subtypeVal sphere_val_ne_zero
    let z (u : Sph n) : Euc n := fderiv ℝ (gradient K.innerSupportFun) u.1 (e ℓ - ⟪u.1, e ℓ⟫_ℝ • u.1)
    have hz_cont : Continuous z :=
      hfd_cont.clm_apply (continuous_const.sub
        ((continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const).smul continuous_subtypeVal))
    have hamb_cont : ∀ r, Continuous (fun u : Sph n ↦ amb r u (z u)) := by
      intro r; induction r with
      | zero => exact continuous_const
      | succ r ih =>
        have hel : Continuous (fun u : Sph n ↦
            LinearMap.elemSymm r (tangentialHessian K.innerSupportFun u.1)) := by
          by_cases hr : r ≤ n
          · exact continuous_elemSymm_tangentialHessian (Nat.le_add_left 1 n) hr hK
          · have hlt : n < r := Nat.lt_of_not_ge hr
            refine continuous_const.congr fun u ↦ (LinearMap.elemSymm_of_gt ?_ _).symm
            rw [finrank_orth_sphere_succ]; exact hlt
        exact (hel.smul hz_cont).sub (hfd_cont.clm_apply ih)
    refine integrable_of_continuous_toSphere
      (((hK_cont.pow 2).mul ((hamb_cont k).inner (𝕜 := ℝ) hz_cont)).congr fun u ↦ ?_)
    change K.innerSupportFun u.1 ^ 2 * ⟪amb k u (z u), z u⟫_ℝ = _
    congr 1; symm
    rw [Submodule.coe_inner, hamb_eq k u, sphereTangentEquiv_mgradient_inner_gradient_eq hK (e ℓ) u,
      coe_tangentialHessian_eq hK2 (fun w _ hc ↦ K.innerSupportFun_smul_of_nonneg w hc)
        (sphere_val_ne_zero u), Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_orth_span_sphere]
  have hgrad_sum_eq :
      (∑ ℓ : Fin (n + 1), ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          ⟪LinearMap.newtonTensor k (tangentialHessian K.innerSupportFun x.1)
              (TauCeti.sphereTangentEquiv (n := n) x (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)),
            TauCeti.sphereTangentEquiv (n := n) x
              (TauCeti.Manifold.mgradient (𝓡 n) (g ℓ) x)⟫_ℝ ∂σ) =
        ∫ x : Sph n, K.innerSupportFun x.1 ^ 2 *
          (LinearMap.elemSymm 1 (tangentialHessian K.innerSupportFun x.1) *
              LinearMap.elemSymm k (tangentialHessian K.innerSupportFun x.1) -
            ((k + 1 : ℕ) : ℝ) *
              LinearMap.elemSymm (k + 1) (tangentialHessian K.innerSupportFun x.1)) ∂σ := by
    rw [← integral_finset_sum_real σ Finset.univ fun ℓ _ ↦ hgrad_int ℓ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, sum_newtonTensor_mgradient_inner_gradient_eq hK k x]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq_eq, hgrad_sum_eq,
    hR_eq] at hsum_ineq
  exact hsum_ineq

end MagicC2Plus

/-! ### Section 3: Lemma 3.1 for all positive convex `C²` functions on `S^n` -/

section MagicConvex

private lemma supportHessian_add_const_eq {n : ℕ} {u : Sph n → ℝ}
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

private lemma euclidGrad_add_const_eq {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (ε : ℝ) (x : Sph n) :
    euclidGrad (fun y : Sph n ↦ u y + ε) x = euclidGrad u x + ε • x.1 := by
  have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
  rw [euclidGrad_eq_add_mgradient huε x, euclidGrad_eq_add_mgradient hu x,
    TauCeti.Manifold.mgradient_add_const, add_smul]
  abel

private lemma exists_uniform_C2_bound_magic {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ x : Sph n, |u x| ≤ M) ∧
      (∀ x : Sph n, ‖euclidGrad u x‖ ≤ M) ∧
      (∀ (x : Sph n) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
        ∀ i : Fin n,
          |(supportHessian_isSymmetric hu x).eigenvalues (finrank_orth_sphere_succ n x) i + ε| ≤
            M + 1) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_euclidGrad hu).continuousOn
  obtain ⟨M₃, hM₃⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuousOn_fderiv_gradient (contDiffOn_homogExt hu)).comp_continuous
      continuous_subtypeVal sphere_val_ne_zero).continuousOn
  refine ⟨max (max (max M₁ M₂) M₃) 1, le_max_right _ _, fun x ↦ ?_, fun x ↦ ?_,
    fun x ε hε0 hε1 i ↦ ?_⟩
  · have h1 := hM₁ x (mem_univ x); rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (hM₂ x (mem_univ x)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · have hsym := supportHessian_isSymmetric hu x
    have hdim := finrank_orth_sphere_succ n x
    let b := hsym.eigenvectorBasis hdim
    let lam := hsym.eigenvalues hdim
    have hlam_le : |lam i| ≤ M₃ := by
      have hbi_norm : ‖(b i : Euc n)‖ = 1 := by
        rw [Submodule.norm_coe]; exact b.orthonormal.1 i
      have hev : (supportHessian u x (b i) : Euc n) = lam i • (b i : Euc n) := by
        rw [hsym.apply_eigenvectorBasis hdim i]; rfl
      have hcoe : (supportHessian u x (b i) : Euc n) =
          fderiv ℝ (gradient (homogExt u)) x.1 (b i : Euc n) :=
        coe_tangentialHessian_eq (contDiffOn_homogExt hu)
          (fun z _ hc ↦ homogExt_smul_of_nonneg u z hc) (sphere_val_ne_zero x) (b i)
      calc |lam i| = ‖lam i • (b i : Euc n)‖ := by
            rw [norm_smul, Real.norm_eq_abs, hbi_norm, mul_one]
        _ = ‖fderiv ℝ (gradient (homogExt u)) x.1 (b i : Euc n)‖ := by rw [← hev, hcoe]
        _ ≤ ‖fderiv ℝ (gradient (homogExt u)) x.1‖ * ‖(b i : Euc n)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M₃ := by rw [hbi_norm, mul_one]; exact hM₃ x (mem_univ x)
    have hleM : |lam i| ≤ max (max (max M₁ M₂) M₃) 1 :=
      hlam_le.trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (abs_add_le _ _).trans (add_le_add hleM (by rw [abs_of_nonneg hε0]; exact hε1))

private lemma abs_elemSymm_add_smul_le_magic {n : ℕ} {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) {M : ℝ} (hM0 : 0 ≤ M)
    (hlam : ∀ (x : Sph n) {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      ∀ i : Fin n,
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
        rw [Finset.abs_prod]
        have hle := prod_le_pow_of_nonneg I (by linarith) (fun _ _ ↦ abs_nonneg _)
          (fun i _ ↦ hlam x hε0 hε1 i)
        rwa [(Finset.mem_powersetCard.mp hI).2] at hle
    _ = (n.choose m : ℝ) * (M + 1) ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Pointwise nonnegativity of `σ₁ σ_k - (k + 1) σ_{k+1}` for any convex `C²` function `u` on `S^n`
(since `σ₁ σ_k - (k + 1) σ_{k+1} = tr(T² S_k(T)) ≥ 0` when `T ≥ 0`). -/
lemma elemSymmSupport_one_mul_sub_succ_nonneg {n : ℕ} (k : ℕ) {u : Sph n → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u) (x : Sph n) :
    0 ≤ elemSymmSupport 1 u x * elemSymmSupport k u x -
      ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x := by
  have hT := supportHessian_isSymmetric hu x
  rw [elemSymmSupport, elemSymmSupport, elemSymmSupport, ← hT.trace_sq_comp_newtonTensor k]
  have hdim := finrank_orth_sphere_succ n x
  let b := hT.eigenvectorBasis hdim
  let lam := hT.eigenvalues hdim
  have hlam_nn (i : Fin n) : 0 ≤ lam i := by
    have hnn := hconv x (b i)
    rw [hT.apply_eigenvectorBasis hdim i, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at hnn
    exact hnn
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  cases k with
  | zero =>
    simp [LinearMap.newtonTensor_zero]
  | succ k' =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.newtonTensor_apply_of_orthonormalBasis b
        (fun j ↦ hT.apply_eigenvectorBasis hdim j) (Nat.succ_pos k') i,
      Nat.succ_sub_one, map_smul, hT.apply_eigenvectorBasis hdim i,
      map_smul, map_smul, hT.apply_eigenvectorBasis hdim i,
      smul_smul, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one]
    have hS : 0 ≤ ∑ I ∈ (Finset.univ.erase i).powersetCard k', ∏ j ∈ I, lam j :=
      Finset.sum_nonneg fun I _ ↦ Finset.prod_nonneg fun j _ ↦ hlam_nn j
    exact mul_nonneg (mul_nonneg hS (hlam_nn i)) (hlam_nn i)

/-- **Lemma 3.1 (Cleared polynomial form for all positive convex `C²` functions on `S^n`)**:
for arbitrary `n, k : ℕ` with `k ≤ n`, and any positive convex `u ∈ C²(S^n)`,
`((∫ u σ_k) * (k ∫ ‖Du‖² u σ_k - ∫ u² (σ₁ σ_k - (k + 1) σ_{k+1}))) ≤ k ‖∫ (u σ_k) • Du‖²`. -/
theorem magic_sigma_k_ineq_cleared_convex {n k : ℕ} (hkn : k ≤ n)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (hpos : ∀ x : Sph n, 0 < u x) :
    (∫ x : Sph n, u x * elemSymmSupport k u x ∂(volume : Measure (Euc n)).toSphere) *
      ((k : ℝ) * (∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x)
          ∂(volume : Measure (Euc n)).toSphere) -
        ∫ x : Sph n, u x ^ 2 *
          (elemSymmSupport 1 u x * elemSymmSupport k u x -
            ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x)
          ∂(volume : Measure (Euc n)).toSphere) ≤
      (k : ℝ) * ‖∫ x : Sph n, (u x * elemSymmSupport k u x) • euclidGrad u x
        ∂(volume : Measure (Euc n)).toSphere‖ ^ 2 := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
      elemSymmSupport_zero, mul_one, sub_self, mul_zero, integral_zero]
    exact le_rfl
  · have hn : 1 ≤ n := le_trans hkpos hkn
    let K₀ : ConvexBody (Euc n) := convexBodyOfConvexOnSphere hu hconv hpos
    have hK₀_supp : K₀.innerSupportFun = homogExt u :=
      innerSupportFun_convexBodyOfConvexOnSphere hu hconv hpos
    have hK₀_c2 : ContDiffOn ℝ 2 K₀.innerSupportFun ({0}ᶜ : Set (Euc n)) := by
      rw [hK₀_supp]; exact contDiffOn_homogExt hu
    have hKε (ε : ℝ) (hε : 0 < ε) :
        (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).IsC2Plus :=
      IsC2Plus.add_closedBall_of_contDiffOn hK₀_c2 0 hε
    have hsupp_eq (ε : ℝ) (hε : 0 < ε) :
        (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun =
          homogExt (fun y : Sph n ↦ u y + ε) := by
      funext z
      rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
        ← innerSupportFun_eq_supportFun_toDual, hK₀_supp, supportFun_closedBall]
      by_cases hz : z = 0
      · simp [homogExt, hz]
      · simp only [homogExt, hz, ↓reduceDIte, map_zero, zero_add, LinearIsometryEquiv.norm_map]
        ring
    obtain ⟨M, hM1, hu_le, hgr_le, hlam⟩ := exists_uniform_C2_bound_magic hu
    have hM0 : 0 ≤ M := by linarith
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    have hlim_V :
        Tendsto (fun ε : ℝ ↦ ∫ x : Sph n, (u x + ε) *
            LinearMap.elemSymm k (supportHessian u x +
              ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) ∂σ)
          (𝓝[>] 0)
          (𝓝 (∫ x : Sph n, u x * elemSymmSupport k u x ∂σ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : Sph n ↦ (M + 1) * ((n.choose k : ℝ) * (M + 1) ^ k))
        ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
        exact (((hu.continuous.add (continuous_const (y := ε))).mul
          (continuous_elemSymmSupport huε k)).congr fun x ↦ by
            change (u x + ε) * LinearMap.elemSymm k (supportHessian (fun y ↦ u y + ε) x) = _
            rw [supportHessian_add_const_eq hu ε x]).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hu_le x)
            (by rw [abs_of_pos hε.1]; exact hε.2.le)))
          (abs_elemSymm_add_smul_le_magic hu hM0 hlam k x hε.1.le hε.2.le) (abs_nonneg _)
          (by positivity)
      · refine ae_of_all _ fun x ↦ ?_
        have h1 : Tendsto (fun ε : ℝ ↦ u x + ε) (𝓝[>] 0) (𝓝 (u x)) := by
          simpa only [add_zero] using
            ((tendsto_const_nhds (x := u x)).add hid).mono_left nhdsWithin_le_nhds
        exact h1.mul ((tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x) k).mono_left
          nhdsWithin_le_nhds)
    have hlim_gradSq :
        Tendsto (fun ε : ℝ ↦ ∫ x : Sph n, ‖euclidGrad u x + ε • x.1‖ ^ 2 *
            ((u x + ε) * LinearMap.elemSymm k (supportHessian u x +
              ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) ∂σ)
          (𝓝[>] 0)
          (𝓝 (∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x) ∂σ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : Sph n ↦ (M + 1) ^ 2 * ((M + 1) * ((n.choose k : ℝ) * (M + 1) ^ k)))
        ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
        have hcont := (((continuous_euclidGrad huε).norm.pow 2).mul
          ((hu.continuous.add (continuous_const (y := ε))).mul
            (continuous_elemSymmSupport huε k))).congr fun x ↦ by
          change ‖euclidGrad (fun y ↦ u y + ε) x‖ ^ 2 *
              ((u x + ε) * LinearMap.elemSymm k (supportHessian (fun y ↦ u y + ε) x)) = _
          rw [euclidGrad_add_const_eq hu ε x, supportHessian_add_const_eq hu ε x]
        exact hcont.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
        have hng : ‖euclidGrad u x + ε • x.1‖ ≤ M + 1 := by
          calc ‖euclidGrad u x + ε • x.1‖
              ≤ ‖euclidGrad u x‖ + ‖ε • x.1‖ := norm_add_le _ _
            _ ≤ M + 1 := by
                rw [norm_smul, Real.norm_of_nonneg hε.1.le, norm_eq_of_mem_sphere x, mul_one]
                linarith [hgr_le x, hε.2]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hng 2)
          (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hu_le x)
              (by rw [abs_of_pos hε.1]; exact hε.2.le)))
            (abs_elemSymm_add_smul_le_magic hu hM0 hlam k x hε.1.le hε.2.le) (abs_nonneg _)
            (by positivity))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      · refine ae_of_all _ fun x ↦ ?_
        have hg1 : Tendsto (fun ε : ℝ ↦ ‖euclidGrad u x + ε • x.1‖ ^ 2) (𝓝[>] 0)
            (𝓝 (‖euclidGrad u x‖ ^ 2)) := by
          have hvec : Tendsto (fun ε : ℝ ↦ euclidGrad u x + ε • x.1) (𝓝 (0 : ℝ))
              (𝓝 (euclidGrad u x)) := by
            simpa only [zero_smul, add_zero] using
              (tendsto_const_nhds (x := euclidGrad u x)).add (hid.smul tendsto_const_nhds)
          exact (hvec.norm.pow 2).mono_left nhdsWithin_le_nhds
        have hu1 : Tendsto (fun ε : ℝ ↦ u x + ε) (𝓝[>] 0) (𝓝 (u x)) := by
          simpa only [add_zero] using
            ((tendsto_const_nhds (x := u x)).add hid).mono_left nhdsWithin_le_nhds
        exact hg1.mul (hu1.mul ((tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x)
          k).mono_left nhdsWithin_le_nhds))
    have hlim_curv :
        Tendsto (fun ε : ℝ ↦ ∫ x : Sph n, (u x + ε) ^ 2 *
            (LinearMap.elemSymm 1 (supportHessian u x +
                ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) *
              LinearMap.elemSymm k (supportHessian u x +
                ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) -
              ((k + 1 : ℕ) : ℝ) * LinearMap.elemSymm (k + 1) (supportHessian u x +
                ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) ∂σ)
          (𝓝[>] 0)
          (𝓝 (∫ x : Sph n, u x ^ 2 *
            (elemSymmSupport 1 u x * elemSymmSupport k u x -
              ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x) ∂σ)) := by
      let Bcurv : ℝ := (n.choose 1 : ℝ) * (M + 1) ^ 1 * ((n.choose k : ℝ) * (M + 1) ^ k) +
        ((k + 1 : ℕ) : ℝ) * ((n.choose (k + 1) : ℝ) * (M + 1) ^ (k + 1))
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : Sph n ↦ (M + 1) ^ 2 * Bcurv)
        ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
        have hcont := (((hu.continuous.add (continuous_const (y := ε))).pow 2).mul
          (((continuous_elemSymmSupport huε 1).mul (continuous_elemSymmSupport huε k)).sub
            (continuous_const.mul (continuous_elemSymmSupport huε (k + 1))))).congr fun x ↦ by
          change (u x + ε) ^ 2 * (LinearMap.elemSymm 1 (supportHessian (fun y ↦ u y + ε) x) *
              LinearMap.elemSymm k (supportHessian (fun y ↦ u y + ε) x) -
            ((k + 1 : ℕ) : ℝ) * LinearMap.elemSymm (k + 1) (supportHessian (fun y ↦ u y + ε) x)) = _
          rw [supportHessian_add_const_eq hu ε x]
        exact hcont.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hu_b : |u x + ε| ^ 2 ≤ (M + 1) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _)
            ((abs_add_le _ _).trans (add_le_add (hu_le x) (by rw [abs_of_pos hε.1]; exact hε.2.le))) 2
        have h1 := abs_elemSymm_add_smul_le_magic hu hM0 hlam 1 x hε.1.le hε.2.le
        have hk := abs_elemSymm_add_smul_le_magic hu hM0 hlam k x hε.1.le hε.2.le
        have hk1 := abs_elemSymm_add_smul_le_magic hu hM0 hlam (k + 1) x hε.1.le hε.2.le
        have hdiff :
            |LinearMap.elemSymm 1 (supportHessian u x +
                  ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) *
                LinearMap.elemSymm k (supportHessian u x +
                  ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ)) -
              ((k + 1 : ℕ) : ℝ) * LinearMap.elemSymm (k + 1) (supportHessian u x +
                  ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))| ≤ Bcurv := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1))]
          exact add_le_add (mul_le_mul h1 hk (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg _))
        exact mul_le_mul hu_b hdiff (abs_nonneg _) (by positivity)
      · refine ae_of_all _ fun x ↦ ?_
        have hu2 : Tendsto (fun ε : ℝ ↦ (u x + ε) ^ 2) (𝓝[>] 0) (𝓝 (u x ^ 2)) := by
          simpa only [add_zero] using
            (((tendsto_const_nhds (x := u x)).add hid).pow 2).mono_left nhdsWithin_le_nhds
        have ht1 := (tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x) 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have htk := (tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x) k).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have htk1 := (tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x) (k + 1)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        exact hu2.mul ((ht1.mul htk).sub (tendsto_const_nhds.mul htk1))
    have hlim_cent :
        Tendsto (fun ε : ℝ ↦ ∫ x : Sph n,
            ((u x + ε) * LinearMap.elemSymm k (supportHessian u x +
              ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ))) •
              (euclidGrad u x + ε • x.1) ∂σ)
          (𝓝[>] 0)
          (𝓝 (∫ x : Sph n, (u x * elemSymmSupport k u x) • euclidGrad u x ∂σ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : Sph n ↦ ((M + 1) * ((n.choose k : ℝ) * (M + 1) ^ k)) * (M + 1))
        ?_ ?_ (integrable_const _) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
        have huε : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun y : Sph n ↦ u y + ε) := hu.add contMDiff_const
        have hcont := (((hu.continuous.add (continuous_const (y := ε))).mul
          (continuous_elemSymmSupport huε k)).smul (continuous_euclidGrad huε)).congr fun x ↦ by
          change ((u x + ε) * LinearMap.elemSymm k (supportHessian (fun y ↦ u y + ε) x)) •
              euclidGrad (fun y ↦ u y + ε) x = _
          rw [supportHessian_add_const_eq hu ε x, euclidGrad_add_const_eq hu ε x]
        exact hcont.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        refine ae_of_all _ fun x ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hng : ‖euclidGrad u x + ε • x.1‖ ≤ M + 1 := by
          calc ‖euclidGrad u x + ε • x.1‖
              ≤ ‖euclidGrad u x‖ + ‖ε • x.1‖ := norm_add_le _ _
            _ ≤ M + 1 := by
                rw [norm_smul, Real.norm_of_nonneg hε.1.le, norm_eq_of_mem_sphere x, mul_one]
                linarith [hgr_le x, hε.2]
        exact mul_le_mul (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hu_le x)
              (by rw [abs_of_pos hε.1]; exact hε.2.le)))
            (abs_elemSymm_add_smul_le_magic hu hM0 hlam k x hε.1.le hε.2.le) (abs_nonneg _)
            (by positivity))
          hng (norm_nonneg _) (by positivity)
      · refine ae_of_all _ fun x ↦ ?_
        have hu1 : Tendsto (fun ε : ℝ ↦ u x + ε) (𝓝[>] 0) (𝓝 (u x)) := by
          simpa only [add_zero] using
            ((tendsto_const_nhds (x := u x)).add hid).mono_left nhdsWithin_le_nhds
        have hvec : Tendsto (fun ε : ℝ ↦ euclidGrad u x + ε • x.1) (𝓝[>] 0) (𝓝 (euclidGrad u x)) := by
          have h0 : Tendsto (fun ε : ℝ ↦ euclidGrad u x + ε • x.1) (𝓝 (0 : ℝ))
              (𝓝 (euclidGrad u x)) := by
            simpa only [zero_smul, add_zero] using
              (tendsto_const_nhds (x := euclidGrad u x)).add (hid.smul tendsto_const_nhds)
          exact h0.mono_left nhdsWithin_le_nhds
        exact (hu1.mul ((tendsto_elemSymm_add_smul_id (supportHessian_isSymmetric hu x) k).mono_left
          nhdsWithin_le_nhds)).smul hvec
    have hL := hlim_V.mul ((hlim_gradSq.const_mul (k : ℝ)).sub hlim_curv)
    have hR := (hlim_cent.norm.pow 2).const_mul (k : ℝ)
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hbase := magic_sigma_k_ineq_cleared_of_isC2Plus hn hkpos hkn (hKε ε hε)
    have hval (x : Sph n) :
        (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun x.1 = u x + ε := by
      rw [hsupp_eq ε hε, homogExt_coe]
    have hgrad_ε (x : Sph n) :
        gradient (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun x.1 =
          euclidGrad u x + ε • x.1 := by
      rw [hsupp_eq ε hε]
      exact euclidGrad_add_const_eq hu ε x
    have hhess_ε (x : Sph n) :
        tangentialHessian (K₀ + ConvexBody.closedBall (0 : Euc n) ε hε.le).innerSupportFun x.1 =
          supportHessian u x + ε • (LinearMap.id : (ℝ ∙ x.1)ᗮ →ₗ[ℝ] (ℝ ∙ x.1)ᗮ) := by
      rw [hsupp_eq ε hε]
      exact supportHessian_add_const_eq hu ε x
    simp_rw [hval, hgrad_ε, hhess_ε] at hbase
    exact hbase

/-- **Lemma 3.1 (Quotient form for positive convex `C²` functions with `0 < ∫ u σ_k dσ`)**:
$$k \int_{\mathbb{S}^n} \|Du\|^2 u \sigma_k \, d\mu \le
  \int_{\mathbb{S}^n} u^2 (\sigma_1 \sigma_k - (k + 1) \sigma_{k+1})\, d\mu +
  k \frac{\|\int_{\mathbb{S}^n} (u \sigma_k) Du \, d\mu\|^2}{\int_{\mathbb{S}^n} u \sigma_k \, d\mu}.$$ -/
theorem magic_sigma_k_ineq_convex {n k : ℕ} (hkn : k ≤ n)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (hpos : ∀ x : Sph n, 0 < u x)
    (hVk : 0 < ∫ x : Sph n, u x * elemSymmSupport k u x ∂(volume : Measure (Euc n)).toSphere) :
    (k : ℝ) * (∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x)
        ∂(volume : Measure (Euc n)).toSphere) ≤
      (∫ x : Sph n, u x ^ 2 *
          (elemSymmSupport 1 u x * elemSymmSupport k u x -
            ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x)
          ∂(volume : Measure (Euc n)).toSphere) +
        (k : ℝ) * ‖∫ x : Sph n, (u x * elemSymmSupport k u x) • euclidGrad u x
            ∂(volume : Measure (Euc n)).toSphere‖ ^ 2 /
          ∫ x : Sph n, u x * elemSymmSupport k u x
            ∂(volume : Measure (Euc n)).toSphere := by
  have hcleared := magic_sigma_k_ineq_cleared_convex hkn hu hconv hpos
  have hdiv :
      (k : ℝ) * (∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x)
          ∂(volume : Measure (Euc n)).toSphere) -
        (∫ x : Sph n, u x ^ 2 *
          (elemSymmSupport 1 u x * elemSymmSupport k u x -
            ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x)
          ∂(volume : Measure (Euc n)).toSphere) ≤
      ((k : ℝ) * ‖∫ x : Sph n, (u x * elemSymmSupport k u x) • euclidGrad u x
          ∂(volume : Measure (Euc n)).toSphere‖ ^ 2) /
        (∫ x : Sph n, u x * elemSymmSupport k u x
          ∂(volume : Measure (Euc n)).toSphere) := by
    rw [le_div_iff₀ hVk, mul_comm]; exact hcleared
  linarith

/-- **Lemma 3.1 (Even positive convex `C²` form — unconditional, no extra `0 < ∫ u σ_k` needed)**:
for every `n : ℕ`, `k ≤ n`, and any positive even convex `u ∈ C²(S^n)`,
$$k \int_{\mathbb{S}^n} \|Du\|^2 u \sigma_k \, d\mu \le
  \int_{\mathbb{S}^n} u^2 (\sigma_1 \sigma_k - (k + 1) \sigma_{k+1})\, d\mu.$$ -/
theorem magic_sigma_k_ineq_even_convex {n k : ℕ} (hkn : k ≤ n)
    {u : Sph n → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) (hconv : IsConvexOnSphere u)
    (heven : IsEvenOnSphere u) (hpos : ∀ x : Sph n, 0 < u x) :
    (k : ℝ) * (∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x)
        ∂(volume : Measure (Euc n)).toSphere) ≤
      ∫ x : Sph n, u x ^ 2 *
        (elemSymmSupport 1 u x * elemSymmSupport k u x -
          ((k + 1 : ℕ) : ℝ) * elemSymmSupport (k + 1) u x)
        ∂(volume : Measure (Euc n)).toSphere := by
  let σ : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
  have hnn_integrand : ∀ x : Sph n, 0 ≤ u x * elemSymmSupport k u x := fun x ↦
    mul_nonneg (hpos x).le (elemSymmSupport_nonneg_of_isConvexOnSphere hu hconv k x)
  have hint_V : Integrable (fun x : Sph n ↦ u x * elemSymmSupport k u x) σ :=
    integrable_of_continuous_toSphere (hu.continuous.mul (continuous_elemSymmSupport hu k))
  have hV_nonneg : 0 ≤ ∫ x : Sph n, u x * elemSymmSupport k u x ∂σ :=
    integral_nonneg hnn_integrand
  rcases eq_or_lt_of_le hV_nonneg with hV0 | hVpos
  · have hae0 : (fun x : Sph n ↦ u x * elemSymmSupport k u x) =ᵐ[σ] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn_integrand hint_V).mp hV0.symm
    have hL0 : ∫ x : Sph n, ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x) ∂σ = 0 := by
      have h0 : (fun x : Sph n ↦ ‖euclidGrad u x‖ ^ 2 * (u x * elemSymmSupport k u x)) =ᵐ[σ]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae0] with x hx
        rw [show u x * elemSymmSupport k u x = 0 from hx, mul_zero]
      rw [integral_congr_ae h0, integral_zero]
    rw [hL0, mul_zero]
    exact integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (elemSymmSupport_one_mul_sub_succ_nonneg k hu hconv x)
  · have hq := magic_sigma_k_ineq_convex hkn hu hconv hpos hVpos
    have hcent := integral_euclidGrad_mul_elemSymmSupport_eq_zero_of_isEven hu heven k
    simpa only [hcent, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] using hq

end MagicConvex

end NonHomogeneousCurvature
