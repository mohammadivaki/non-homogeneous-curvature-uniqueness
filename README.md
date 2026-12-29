# Formalization of `arXiv:2307.06252v2`

> **Version formalized** · [arXiv:2307.06252v2](https://arxiv.org/abs/2307.06252v2) (14 July 2023). Section, theorem, lemma and equation references follow the [7-page preprint](https://arxiv.org/pdf/2307.06252v2).

Lean 4 (`v4.37.0`) formalization of *Uniqueness of solutions to a class of non-homogeneous curvature problems* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Uniqueness of solutions to a class of non-homogeneous curvature problems*
- **Author** · Mohammad N. Ivaki
- **Source** · [arXiv:2307.06252v2](https://arxiv.org/abs/2307.06252v2) · [PDF](https://arxiv.org/pdf/2307.06252v2)
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Disclaimer of warranties** · [Section 5 of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5) applies to the material distributed under that license.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization builds on [PaperLib](https://github.com/google-deepmind/formal-papers) (`v4.37.0`) and its dependencies (TauCeti and mathlib).
- **Formalization license** · The project has no repository-wide license. Dependencies retain their own licenses.

## Architecture

- [**Theorem 1.1**](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L545) · Even, positive, convex $C^2$ solutions to $\sum_k \alpha_k u\sigma_k = \varphi(u,|Du|)$ on $\mathbb{S}^n$ are constant, yielding Firey’s (1974) [kinematic measure uniqueness](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L577) in the even isotropic case.
- [**Theorem 1.2**](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L91) · Smooth, strictly convex hypersurfaces with $h>0$ solving $\varphi(h,|Dh|)\mathcal{K}=1$ are rescalings of $\mathbb{S}^n$; when $\partial_1\varphi=0$ and $0\notin\partial K$ (so $|Dh|>0$ while $h$ may take negative values), the [same conclusion](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L210) holds with no sign assumption on $h$.
- [**Corollary 1.3**](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L488) · Smooth, strictly convex hypersurfaces solving the isotropic $L_p$-Gaussian–Minkowski equation $h^{p-1}e^{\frac{1}{2}|Dh|^2}\mathcal{K}=c$ are rescalings of $\mathbb{S}^n$ for $p>1$ with $h>0$, and for [$p=1$](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L411) with no sign assumption on $h$ (including $0\in\partial K$). The specialization $\partial_2\varphi=0$ gives [isotropic Orlicz–Minkowski uniqueness](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L330).

## Source Correspondence

[NonHomogeneousCurvature.lean](NonHomogeneousCurvature.lean) imports the project. The declarations belong to the namespace `NonHomogeneousCurvature`.

<details open>
<summary>Statements and proofs</summary>

- **§2.** We set up the [homogeneous extension, Euclidean gradient, support Hessian and elementary symmetric functions](NonHomogeneousCurvature/Background.lean#L213), the [Laplace–Beltrami identity](NonHomogeneousCurvature/Background.lean#L333) $\sigma_1 = \bar{\Delta}u + nu$, [spherical integration by parts](NonHomogeneousCurvature/Background.lean#L703), [vanishing of the centroid](NonHomogeneousCurvature/Background.lean#L822) $\int u\sigma_k Du\,d\mu = 0$ for even $u$, and the [squared-support Newton-tensor identity](NonHomogeneousCurvature/Background.lean#L1266) for positive convex $C^2$ functions.
- **Lemma 3.1.** We extend PaperLib’s weighted Poincaré inequality from $C^2(\mathbb{S}^n)$ to [$C^1(\mathbb{S}^n)$](NonHomogeneousCurvature/MagicInequality.lean#L683) by Euclidean bump mollification of the $0$-homogeneous radial extension. Applying it to the coordinates of $Dh$ yields the inequality for [$C^2_+$ bodies](NonHomogeneousCurvature/MagicInequality.lean#L924) without a $C^3$ assumption, and passing $\varepsilon\to 0^+$ on $K_u + \overline{B}(0,\varepsilon)$ gives the inequality for [all positive convex $u\in C^2(\mathbb{S}^n)$](NonHomogeneousCurvature/MagicInequality.lean#L1474) and its [even form](NonHomogeneousCurvature/MagicInequality.lean#L1507).
- **Lemma 3.2.** Using polar duality, we bridge `ConvexBody.IsSmoothStrictlyConvex` to PaperLib’s `HypersurfaceRigidity.heintzeKarcher_inequality` and prove the [Gauss-map surface area formula](NonHomogeneousCurvature/HeintzeKarcherBridge.lean#L845) $\int_{\partial K} g\,d\mathcal{H}^n = \int_{\mathbb{S}^n} (g\circ Dh)/\mathcal{K}\,d\mu$ globally by comparing the weighted Lipschitz coarea formula on $\{1/2 < h_{K^\circ} < 1\}$ with the change of variables $\Phi(z)=\|z\|\nabla h_K(z)$. Translating an interior point to the origin and cancelling $\int \langle p_0, x\rangle \mathcal{K}^{-1}\,d\mu = 0$ gives [$\int (\bar{\Delta}h/\mathcal{K})\,d\mu \ge 0$](NonHomogeneousCurvature/HeintzeKarcherBridge.lean#L1069) with no sign assumption on $h$.
- **Theorem 1.1.** Combining Lemma 3.1 with the divergence-free Newton-tensor identity and integration by parts gives [constancy of $u$](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L93) in [Theorem 1.1](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L545) and [Firey’s (1974) uniqueness corollary](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L616) for origin-symmetric $C^2_+$ bodies. An [active positive witness on $\mathbb{S}^2$](NonHomogeneousCurvature/MixedChristoffelMinkowski.lean#L666) checks non-vacuity of the hypotheses.
- **Theorem 1.2.** Substituting $\mathcal{K}^{-1}=\varphi(h,|Dh|)$ into Lemma 3.2 and integrating by parts directly gives [Theorem 1.2 for $h>0$](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L91) and, when $\partial_1\varphi=0$ and $0\notin\partial K$ (so $|Dh|>0$ while $h$ may take negative values), the [sign-free case](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L210) for $\varphi$ on $\mathbb{R}\times(0,\infty)$.
- **Corollary 1.3 and Orlicz–Minkowski.** Specializing Theorem 1.2 gives [isotropic Orlicz–Minkowski uniqueness](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L330) and the $L_p$-Gaussian–Minkowski uniqueness for [$p>1$](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L354). For [$p=1$](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L411), direct integration by parts on $c^{-1}e^{\frac{1}{2}|Dh|^2}$ applies with no assumption on the sign of $h$ or the position of $0$ relative to $K$; both ranges are combined in [Corollary 1.3](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L488), together with a [unit-ball witness on $\mathbb{S}^2$](NonHomogeneousCurvature/GaussCurvatureUniqueness.lean#L514).

</details>

## Formalization Notes

1. **Scope of Lemma 3.1.** Lemma 3.1 is formalized for all positive convex $u\in C^2(\mathbb{S}^n)$, matching the hypothesis of Theorem 1.1 without adding a $C^3$ or strict-convexity assumption. The broader $k$-convex version citing [GMTZ10, Thm. 4.1] is not used in Theorem 1.1 and is not included.
2. **Remark 1.4.** The anisotropic extension mentioned in Remark 1.4 (whose proof is omitted in the preprint) is not included.

## Build and Verification

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and its dependencies. [Verify.lean](Verify.lean) checks all 6 modules for incomplete proofs and project axioms, permits only `propext`, `Classical.choice` and `Quot.sound`, and independently checks the signatures of all principal results. [Replay.lean](Replay.lean) rechecks all project declarations in the Lean kernel over the imported libraries.
