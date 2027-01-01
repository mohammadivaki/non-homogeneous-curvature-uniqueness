# Formalization of `arXiv:2307.06252v2`

> **Version formalized** · [arXiv:2307.06252v2](https://arxiv.org/abs/2307.06252v2) (14 July 2023). Numbering and page references follow the [7-page preprint](https://arxiv.org/pdf/2307.06252v2).

Lean 4 (`v4.37.0`) formalization of *Uniqueness of solutions to a class of non-homogeneous curvature problems* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Uniqueness of solutions to a class of non-homogeneous curvature problems*
- **Author** · Mohammad N. Ivaki
- **Source** · [arXiv:2307.06252v2](https://arxiv.org/abs/2307.06252v2) · [PDF](https://arxiv.org/pdf/2307.06252v2)
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Disclaimer of warranties** · [Section 5 of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5) applies to the material distributed under that license.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization builds on [PaperLib](https://github.com/google-deepmind/formal-papers) (`v4.37.0`) and its dependencies (TauCeti and mathlib).
- **Formalization license** · The project has no repository-wide license. Dependencies have their own licenses.

## Architecture

- [**Theorem 1.1**](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L545) · Even, positive, convex $C^2$ solutions to

  <div align="center">

  $\displaystyle \sum_k \alpha_k u\sigma_k=\varphi(u,|Du|)$

  </div>

  on $\mathbb{S}^n$ are constant, yielding Firey’s (1974) [kinematic measure uniqueness](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L577) in the even isotropic case.
- [**Theorem 1.2**](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L91) · Smooth, strictly convex hypersurfaces with $h\gt 0$ solving $\varphi(h,|Dh|)\mathcal{K}=1$ are rescalings of $\mathbb{S}^n$; when $\partial_1\varphi=0$ and $0\notin\partial K$ (in which case $|Dh|\gt 0$ while $h$ may take negative values), the [same conclusion](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L210) holds with no sign assumption on $h$.
- [**Corollary 1.3**](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L488) · Smooth, strictly convex hypersurfaces solving the isotropic $L_p$-Gaussian–Minkowski equation

  <div align="center">

  $\displaystyle h^{p-1}e^{\frac{1}{2}|Dh|^2}\mathcal{K}=c$

  </div>

  are rescalings of $\mathbb{S}^n$ for $p\gt 1$ with $h\gt 0$, and for $p=1$ [with no sign assumption](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L411) on $h$ (including $0\in\partial K$). The specialization $\partial_2\varphi=0$ yields [isotropic Orlicz–Minkowski uniqueness](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L330).

## Source Correspondence

[NonHomogeneousCurvature.lean](NonHomogeneousCurvature.lean) imports the project. The declarations belong to the namespace `NonHomogeneousCurvature`.

<details>
<summary>Statements and proofs</summary>

- **§2** · We set up the [homogeneous extension, Euclidean gradient, support Hessian and elementary symmetric functions](NonHomogeneousCurvature/Background.lean#L213), the [Laplace–Beltrami identity](NonHomogeneousCurvature/Background.lean#L333) $\sigma_1=\bar{\Delta}u + nu$, [spherical integration by parts](NonHomogeneousCurvature/Background.lean#L703), [vanishing of the centroid](NonHomogeneousCurvature/Background.lean#L822) $\int u\sigma_k Du\thinspace d\mu=0$ for even $u$, and the [squared-support Newton-tensor identity](NonHomogeneousCurvature/Background.lean#L1266) for positive convex $C^2$ functions.
- **Lemma 3.1** · We extend PaperLib’s weighted Poincaré inequality from $C^2(\mathbb{S}^n)$ to $C^1(\mathbb{S}^n)$ by [Euclidean bump mollification](NonHomogeneousCurvature/MagicInequality.lean#L683) of the $0$-homogeneous radial extension. Applying the inequality to the coordinates of $Dh$, we obtain the result for [bodies of class](NonHomogeneousCurvature/MagicInequality.lean#L924) $C^2_+$ without a $C^3$ assumption. Letting $\varepsilon\to 0^+$ on $K_u + \overline{B}(0,\varepsilon)$, we obtain the inequality for [all positive convex functions](NonHomogeneousCurvature/MagicInequality.lean#L1474) $u\in C^2(\mathbb{S}^n)$ and its [even form](NonHomogeneousCurvature/MagicInequality.lean#L1507).
- **Lemma 3.2** · Using polar duality, we bridge `ConvexBody.IsSmoothStrictlyConvex` to PaperLib’s `HypersurfaceRigidity.heintzeKarcher_inequality` and prove the [Gauss-map surface area formula](NonHomogeneousCurvature/HeintzeKarcherBridge.lean#L845)

  <div align="center">

  $\displaystyle \int_{\partial K}g\thinspace d\mathcal{H}^n=\int_{\mathbb{S}^n}\frac{g\circ Dh}{\mathcal{K}}\thinspace d\mu$

  </div>

  globally by comparing the weighted Lipschitz coarea formula on $\lbrace 1/2\lt h_{K^\circ}\lt 1\rbrace$ with the change of variables $\Phi(z)=\lVert z\rVert\nabla h_K(z)$. After translating an interior point to the origin, we use

  <div align="center">

  $\displaystyle \int \langle p_0, x\rangle \mathcal{K}^{-1}\thinspace d\mu=0$

  </div>

  to obtain

  <div align="center">

  $\displaystyle \int\frac{\bar{\Delta}h}{\mathcal{K}}\thinspace d\mu\geq 0$

  </div>

  [with no sign assumption](NonHomogeneousCurvature/HeintzeKarcherBridge.lean#L1069) on $h$.
- **Theorem 1.1** · Combining Lemma 3.1 with the divergence-free Newton-tensor identity and integrating by parts, we obtain [constancy](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L93) of $u$ in [Theorem 1.1](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L545) and [Firey’s (1974) uniqueness corollary](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L616) for origin-symmetric $C^2_+$ bodies. An [active positive witness](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L666) on $\mathbb{S}^2$ checks non-vacuity of the hypotheses.
- **Theorem 1.2** · Substituting $\mathcal{K}^{-1}=\varphi(h,|Dh|)$ into Lemma 3.2 and integrating by parts yields [Theorem 1.2](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L91) for $h\gt 0$ and, when $\partial_1\varphi=0$ and $0\notin\partial K$ (in which case $|Dh|\gt 0$ while $h$ may take negative values), the [sign-free case](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L210) for $\varphi$ on $\mathbb{R}\times(0,\infty)$.
- **Corollary 1.3 and Orlicz–Minkowski** · From Theorem 1.2 we deduce [isotropic Orlicz–Minkowski uniqueness](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L330) and the $L_p$-[Gaussian–Minkowski uniqueness](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L354) for $p\gt 1$. For $p=1$, [direct integration by parts](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L411) on $c^{-1}e^{\frac{1}{2}|Dh|^2}$ applies with no assumption on the sign of $h$ or the position of $0$ relative to $K$; both ranges are combined in [Corollary 1.3](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L488), together with a [unit-ball witness](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L514) on $\mathbb{S}^2$.

</details>

## Formalization Notes

### 1. Remark 1.4

The anisotropic extension mentioned in Remark 1.4 (whose proof is omitted in the preprint) is not included.

### 2. Scope of Lemma 3.1

Lemma 3.1 is formalized for positive convex $u\in C^2(\mathbb{S}^n)$, which suffices for Theorem 1.1; the broader $k$-convex case citing [GMTZ10, Thm. 4.1] is not included.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks all 6 modules for incomplete proofs and project axioms, permits only `propext`, `Classical.choice` and `Quot.sound`, and independently checks the signatures of all principal results.

[Replay.lean](Replay.lean) rechecks all project declarations in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import NonHomogeneousCurvature
open NonHomogeneousCurvature

#check theorem_1_1_sigma_k_soliton
#check theorem_1_2_gauss_uniqueness
#check theorem_1_2_gauss_uniqueness_no_sign
#check corollary_1_3_lp_gaussian_minkowski

#print axioms theorem_1_1_sigma_k_soliton
#print axioms theorem_1_2_gauss_uniqueness
#print axioms theorem_1_2_gauss_uniqueness_no_sign
#print axioms corollary_1_3_lp_gaussian_minkowski
```

</details>
