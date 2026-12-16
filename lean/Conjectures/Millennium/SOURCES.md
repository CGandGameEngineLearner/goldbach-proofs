# Sources for twelve Millennium tasks

下列十二题的辅助文件取自 OpenAI 的 NavierStokesAndEuler 项目，各题入口将原定理应用于题面。

OpenAI wrote the six source modules in [openai/NavierStokesAndEuler at
`f9e8bc5b38b6e212696e8a30e3e91517af887bbd`](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd).
The [project metadata](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/formalization.yaml)
lists OpenAI as author and [Apache-2.0](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/LICENSE)
as the license. [LICENSE](LICENSE) reproduces that license for the files
listed here. The six modules carry no separate copyright or attribution
notices, and the repository has no `NOTICE` file at this revision.

Each linked entry file applies the indicated theorem to the task statement.
Its helpers live in the directory with the same name as the entry file,
without the `.lean` extension. Each helper keeps its upstream filename.

## Parameter integrals

All five tasks copy [`NavierStokes/SmoothParameterIntegral.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/SmoothParameterIntegral.lean) unchanged.

| Task and entry file | Theorem from `SmoothParameterIntegral.lean` |
| --- | --- |
| [`L-millennium-real-parameter-integral-jets`](RealParameterIntegralJets.lean) | `iteratedDeriv_integral` |
| [`L-millennium-integral-jet-curry`](IntegralJetCurry.lean) | `hasFDerivAt_integral_jet` |
| [`L-millennium-integral-taylor-jets`](IntegralTaylorJets.lean) | `hasFTaylorSeriesUpTo_integral` |
| [`L-millennium-open-domain-taylor-integral`](OpenDomainTaylorIntegral.lean) | `hasFTaylorSeriesUpToOn_integral` |
| [`L-millennium-compact-interval-parameter-smooth`](CompactIntervalParameterSmooth.lean) | `contDiffOn_integral_Ioc_of_continuous_jet` |

## Even functions and radial derivatives

All five tasks copy `SmoothParameterIntegral.lean` unchanged and adapt
[`NavierStokes/EvenSmoothDescent.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/EvenSmoothDescent.lean). They redirect imports to the local helpers.

| Task and entry file | Theorem from `EvenSmoothDescent.lean` |
| --- | --- |
| [`L-millennium-scaled-mean-derivatives`](ScaledMeanDerivatives.lean) | `iteratedDeriv_average` |
| [`L-millennium-radial-origin-right-derivative`](RadialOriginRightDerivative.lean) | `hasDerivWithinAt_descent_zero` |
| [`L-millennium-radial-iterate-descent`](RadialIterateDescent.lean) | `iteratedDerivWithin_descent` |
| [`L-millennium-local-even-square-smooth`](LocalEvenSquareSmooth.lean) | `contDiffOn_descent_local` |
| [`L-millennium-even-germ-factorial-jet`](EvenGermFactorialJet.lean) | `iteratedDerivWithin_descent_zero_local` |

The first three copies of `EvenSmoothDescent.lean` end after the indicated
theorem and omit the unused `SmoothCutoffs` import. The last two keep the
whole module and include an unchanged copy of [`NavierStokes/SmoothCutoffs.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/SmoothCutoffs.lean).

## Complex antiderivative

[`L-millennium-complex-radial-antiderivative`](ComplexRadialAntiderivative.lean)
uses the radial segment integral in [`NavierStokes/AnalyticPrimitive.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/AnalyticPrimitive.lean).
The local copy ends after `hasDerivAt_primitive`, which the entry file
applies to the given convex open set.

## Compactly supported extension

[`L-millennium-compact-borel-banach`](CompactBorelBanach.lean) applies
`exists_smooth_compact_extension` from [`NavierStokes/BorelExtension.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/BorelExtension.lean).
The port changes its two local imports and copies
[`NavierStokes/DiagonalScale.lean`](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/DiagonalScale.lean) and `SmoothCutoffs.lean` unchanged.
