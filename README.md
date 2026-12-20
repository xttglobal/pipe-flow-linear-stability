# Linear stability of Hagen–Poiseuille flow at every Reynolds number

For the no-slip linearisation about the parabolic profile in a circular pipe, the supremum of the real parts of the modal eigenvalues is strictly negative at every positive Reynolds number. The analytic semigroup gives exponential decay in the energy norm for every square-integrable solenoidal initial velocity with zero normal trace. At each fixed Reynolds number one estimate holds on the infinite pipe and for all axial periods. It allows transient growth and gives no explicit rate.

Paper: ([doi:10.5281/zenodo.25445398](https://doi.org/10.5281/zenodo.25445398))

## Contents

- [Lean project](lean/) and [verification record](lean/VERIFY.md)
- [Paper](paper/paper.pdf) and [self-contained LaTeX source](paper/paper.tex)
- [Replay instructions](REPLAY.md), organised by computation number
- [Energy determinant](certificates/energy/) for Computation 2.1
- [Certificate inventory](certificates/notes/certificate-results.log), programs, input partitions and full returns for Computations 2.1, 3.1, 6.1–6.2 and 7.1–7.3
- [Historical logs](certificates/historical/) retained for provenance
- [Eigen download](fetch-eigen.sh) and [short replay](sample.sh), with [sample logs](samples/)
- [SHA-256 manifest](SHA256SUMS) covering all files except itself and the two citation documents README.md and CITATION.cff

From a clean copy run `sha256sum -c --quiet SHA256SUMS` before fetching headers. The [replay guide](REPLAY.md) lists the full runs of record for all seven tests. They reject non-finite operands before taking extrema, comparing bounds or excluding boxes. Samples and historical logs supply no part of the proof.

## Formal verification

[Pipeflow.linearStability](lean/Pipeflow/Main.lean) proves [Pipeflow.LinearStability](lean/Pipeflow/Statement.lean) from 22 analytic hypotheses formulated from the cited results and six mathematical consequences of seven computer-assisted tests. For each positive Reynolds number every fibre has a greatest modal real part. Their least upper bound M is strictly negative. A single C ≥ 1 works on the infinite pipe and for all positive axial periods. Every solenoidal datum of zero normal trace has a unique continuous mild solution, bounded in energy norm by C exp(Mt/2) times its initial norm for every t ≥ 0.

The transverse circular components have orders n + 1 and n − 1. First derivatives of the zero extension impose no slip, with second velocity derivatives and pressure derivatives tested in the interior. Orthogonality to H¹ gradients imposes incompressibility and zero normal trace. Testing the velocity equation against that space gives the projected operator. For a mild solution the time primitive belongs to the generator domain and its image is the velocity increment. This describes the semigroup orbit. Analyticity is not a separate Lean conclusion.

Lean uses completeness of pencil chains for modal nonemptiness, moments for the necessary wall determinant and a shifted Hilbert direct sum over pipes for decay. The [verification record](lean/VERIFY.md) gives the commands, pins, source digest and scope of kernel replay. Run Lake commands in `lean/`.

### Analytic hypotheses (a)

These arguments use weak derivatives and operator graphs. Apply real equations to real and imaginary parts componentwise. Regular defining functions give boundary charts. Compact boundary gives a finite cover and only finitely many components on bounded sets. For density and zero extension on unbounded sets, cut off at infinity and use finitely many local charts. The zero extension tests the trace of the function alone.

| Argument | Result | Reference |
|---|---|---|
| `maurin` | On a bounded domain with the cone property in dimension below four, a bounded linear map from a Hilbert space into H² is Hilbert–Schmidt into L². The balls and joining segments give a uniform cone. The finitely many weak derivative bounds give a bounded lift into H². Composition with the embedding gives compactness and square summability on every orthonormal sequence. Restrict to the separable closed span of the adjoint range, with zero on its orthogonal complement. | Adams and Fournier, Sobolev Spaces, 2nd ed., Thm. 6.61, and Reed and Simon, Methods of Modern Mathematical Physics I, VI.22(a,e). |
| `keldysh` | Completeness of the chains of I − T − zH on a separable Hilbert space for compact T and compact injective self-adjoint H of finite order. Singular values are the eigenvalue moduli with multiplicity. Round a summable power up to an integer since only finitely many values exceed one. | Gohberg and Krein, Introduction to the Theory of Linear Nonselfadjoint Operators in Hilbert Space, Russian ed., 1965, V §8, Thm. 8.2. |
| `hcount` | A compact operator on a complex Banach space has countable spectrum. Take the finite sets in annuli away from zero, then add zero. | Rudin, Functional Analysis, 2nd ed., Thm. 4.25(c). |
| `rellich` | Compactness in L² of bounded H¹ sets on bounded regular domains. Take the closure in L² of the bounded H¹ image. | Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Thm. 9.16. |
| `density` | Approximation in H¹ on a C¹ open set by restrictions of smooth functions of compact support. | Brezis, Cor. 9.8. |
| `brezis` | The zero extension characterises H¹₀ on C¹ open sets. | Brezis, Prop. 9.18. |
| `hs` | Unique Dirichlet Stokes solution with H² velocity and mean-zero H¹ pressure for L² forcing and mean-zero H¹ divergence on a bounded connected C¹,¹ domain. Combine weak solvability and regularity. Normalise pressure by connectedness and negate the forcing for Δu − ∇p = f. | Boyer and Fabrie, Mathematical Tools for the Study of the Incompressible Navier–Stokes Equations and Related Models, IV.5.2 and IV.5.8. |
| `hp` | Unique H² solution of the Dirichlet Poisson problem for L² data on the same domains. Use Δu = −f and the zero trace criterion. | Gilbarg and Trudinger, Elliptic Partial Differential Equations of Second Order, Thm. 9.15. |
| `evans` | Global higher regularity for the uniformly elliptic Dirichlet problem in divergence form. The skew part times second derivatives cancels. Move its coefficient derivatives times first derivatives to the forcing. With Cᵐ⁺¹ coefficients these terms are in Hʲ given Hʲ⁺¹, so apply the symmetric result for j = 0 through m. | Evans, Partial Differential Equations, 2nd ed., §6.3.2, Thm. 5. |
| `temam` | Higher regularity of velocity and pressure for stationary Stokes with prescribed divergence and boundary data. For d ≥ 2, m ≥ 1, 1 < q < ∞ and positive viscosity subtract the W^(m+2,q) lift. Forcing of order m and divergence of order m + 1 give velocity and pressure of orders m + 2 and m + 1. The weak solution supplies compatibility componentwise. Pressure constants preserve regularity. | Temam, Navier–Stokes Equations, 1977, I §2.5, Prop. 2.2. |
| `stein` | Simultaneous extension for all integer Sobolev orders on a bounded C¹ domain. One extension works for all orders including zero and all 1 ≤ q ≤ ∞. | Stein, Singular Integrals and Differentiability Properties of Functions, VI §3, Thm. 5. |
| `sobolev` | Whole-space Sobolev embedding into continuously differentiable functions of order j when the excess order times the integrability exponent exceeds the dimension. Only a Cʲ representative is required for finite q ≥ 1. | Adams and Fournier, Thm. 4.12 I A. |
| `whitney` | A smooth even real function is a smooth function of the square. The even Taylor expansion gives smoothness at zero in the squared variable. Extend the half-line function smoothly to the real line. | Golubitsky and Guillemin, Stable Mappings and Their Singularities, IV §3, Example A. |
| `hCC` | A residue eigenvector without positive-integer resonance gives an analytic Frobenius factor. The divisors (μ + k)I − B(τ) are invertible for integers k ≥ 1. The power of the absolute distance has logarithmic derivative μ/(t − τ) on either side. | Coddington and Carlson, Linear Ordinary Differential Equations, Thm. 6.1. |
| `hTeschl` | An analytic inhomogeneous linear system has a unique solution for given initial data on a simply connected complex domain. Adjoin a constant coordinate and continue along paths by local uniqueness. | Teschl, Ordinary Differential Equations and Dynamical Systems, Thm. 4.7. |
| `sohr` | Helmholtz decomposition with locally square-integrable potentials and the nonnegative self-adjoint Dirichlet Stokes operator with H² domain inclusion on uniform C² domains. The proper connected domain may be unbounded. The projected negative Laplacian has domain in the H¹ closure of solenoidal tests. | Sohr, The Navier–Stokes Equations, II.2.5.1 and III.2.1.1(a,d). |
| `taylorI` | Support characterisation of H¹₀ on smooth compact domains, in periodic coordinates. Use finitely many quotient charts including charts across the seam. | Taylor, Partial Differential Equations I, 2nd ed., Ch. 4 §5 (5.1). |
| `taylorIII` | On such flat quotients the nonnegative self-adjoint Stokes operator acts by the projected negative Laplacian on a domain contained in H² and in the H¹ closure of solenoidal tests. Use no slip and solenoidal density on the quotient. Flatness removes the curvature terms. | Taylor, Partial Differential Equations III, 2nd ed., Ch. 17 §5, Lemma 5.1, Prop. 5.2 and (5.14). |
| `hRange` | For a dissipative operator, surjectivity at one positive shift gives the whole positive resolvent ray. The inverse bound 1/r propagates surjectivity by the Neumann series without assuming density. | Engel and Nagel, One-Parameter Semigroups for Linear Evolution Equations, II.3.14(ii). |
| `hGen` | Generation with the bound ‖T(t)‖ ≤ exp(ct) is equivalent to the real or complex resolvent criterion for a closed densely defined operator. Shift by c for the contraction criterion. Use the right derivative at zero and bounds 1/(r − c) and 1/(Re z − c). | Engel and Nagel, II.3.6. |
| `hOrbit` | Continuous integrated solutions are precisely semigroup orbits. The single-valued graph at time zero forces the initial value. | Engel and Nagel, II.6.3–4. |
| `hGP` | Exponential stability on a Hilbert space is equivalent to a uniformly bounded resolvent on the open right half-plane. Onto shifts and a common lower norm bound give the inverse bound without a prior semigroup bound. | Engel and Nagel, V.1.11. |

### Consequences of the finite tests (b)

The [replay guide](REPLAY.md) identifies each program, input and record. Paths in the last column start in `certificates/`.

| Argument | Computation and supporting section | Consequence used | Folders |
|---|---|---|---|
| `hcheck` | 2.1, §9 | For orders 1 to 10 on the two prescribed intervals, each column has four summable series and the wall determinant is nonzero. | [`energy/`](certificates/energy/) |
| `hsign` | 3.1, §10 | The three product inequalities hold on both terminal faces for each sign, with positive interval length. | [`notes/n0-real/`](certificates/notes/n0-real/), [`notes/replay/`](certificates/notes/replay/) |
| `hboxes` | 6.1–6.2, §11 | The same 37,554 boxes cover the admissible triples and separate the two trace spaces at the comparison point. | [`notes/wall-scalar/`](certificates/notes/wall-scalar/), [`notes/compact-plane/`](certificates/notes/compact-plane/) |
| `hstart` | 7.1, §11 | The first form is positive on nonzero regular traces at the physical points of the 27 entry faces. | [`notes/contour/`](certificates/notes/contour/), [`notes/replay/`](certificates/notes/replay/) |
| `hderiv` | 7.2, §12 | The Hermitian tests on states and derivatives satisfying the six equations are positive on each active side for nonzero states. | [`notes/contour/`](certificates/notes/contour/), [`notes/replay/`](certificates/notes/replay/) |
| `hwall` | 7.3, §13 | The second form is negative on nonzero wall traces at the cap or ray match. | [`notes/contour/`](certificates/notes/contour/), [`notes/replay/`](certificates/notes/replay/) |

In (2.2) Lean uses the lower bound 5.78 for j₀². The series majorant in §9 gives summability independently of determinant separation. At the common edge of 3.1 the cap bound 3/5 suffices. The hypothesis `hboxes` requires a single cover, with separation on each closed box including any face at l = 0. For n ≥ 1 the order of vanishing gives finite radial and angular energy at zero. With the zero wall value this gives a Dirichlet field on the disc. The first Bessel mode attains the radial infimum jₙ². The scaled entry faces in `hstart` require no lower bound on κ. The formalisation absorbs the scale of the second slow coordinate into the matrix coefficients. It proves the differentiation rule and uses `hderiv` only on sides of positive length. The interval arithmetic, enclosures and certificate programs are outside Lean.

### Further unformalised steps (c)

There are no additional arguments to the theorem. Passing from the cited formulations to these hypotheses, and from the finite records to the six mathematical assertions, is external to Lean.

### Proof index

We omit the namespace `Pipeflow`. Numbers refer to sections or numbered results. The last six entries are hypotheses in `Main.lean`.

| Result | Name | File |
|---|---|---|
| 1.1 Statement | `LinearStability` | [Statement.lean](lean/Pipeflow/Statement.lean) |
| 1.1 Conditional theorem | `linearStability` | [Main.lean](lean/Pipeflow/Main.lean) |
| 2 Modal nonemptiness | `sectorExistence` | [SectorStokes.lean](lean/Pipeflow/SectorStokes.lean) |
| 2 Closedness and persistence | `modalGraphsAll` | [ModalGraph.lean](lean/Pipeflow/ModalGraph.lean) |
| 2 Regular radial fields | `regularCartesian` | [RegularCartesian.lean](lean/Pipeflow/RegularCartesian.lean) |
| 2 Numerical range | `radialRange` | [RadialEnergy.lean](lean/Pipeflow/RadialEnergy.lean) |
| 2 Zero axial frequency | `radialZero` | [RadialEnergy.lean](lean/Pipeflow/RadialEnergy.lean) |
| 2 Energy margin | `energyMargin` | [EnergyMargin.lean](lean/Pipeflow/EnergyMargin.lean) |
| 2 First crossing | `firstNeutral` | [Crossing.lean](lean/Pipeflow/Crossing.lean) |
| 3 Interior estimate | `zeroInterior` | [ZeroInterior.lean](lean/Pipeflow/ZeroInterior.lean) |
| 3 Last interval | `terminalBound` | [ZeroTerminal.lean](lean/Pipeflow/ZeroTerminal.lean) |
| 3 Axisymmetric exclusion | `axisExclusion` | [AxisExclusion.lean](lean/Pipeflow/AxisExclusion.lean) |
| 3 Integral sign argument | `zeroLastTest` | [ZeroTest.lean](lean/Pipeflow/ZeroTest.lean) |
| 4 Neutral wave equations | `reduceWave` | [WaveReduction.lean](lean/Pipeflow/WaveReduction.lean) |
| 4 Integral inequalities | `wavePairings` | [WavePairings.lean](lean/Pipeflow/WavePairings.lean) |
| 4 Frequency bound | `frequencyWidth` | [FrequencyWidth.lean](lean/Pipeflow/FrequencyWidth.lean) |
| 4 Speed bound | `speedBound` | [SpeedBound.lean](lean/Pipeflow/SpeedBound.lean) |
| 5 Regular germ | `sixGerm` | [SixGerm.lean](lean/Pipeflow/SixGerm.lean) |
| 5 Analytic continuation | `globalSix` | [GlobalSix.lean](lean/Pipeflow/GlobalSix.lean) |
| 6 Trivial intersection test | `compactMatch` | [CompactMatch.lean](lean/Pipeflow/CompactMatch.lean) |
| 6 Regular and wall traces | `matchTrace` | [CompactMatch.lean](lean/Pipeflow/CompactMatch.lean) |
| 7 Agreement at the join | `Contour.agreement` | [ContourSepJoin.lean](lean/Pipeflow/ContourSepJoin.lean) |
| 7 Choice of match | `Contour.matching` | [ContourSepThreshold.lean](lean/Pipeflow/ContourSepThreshold.lean) |
| 7 Separation | `contourSeparation` | [ContourSeparation.lean](lean/Pipeflow/ContourSeparation.lean) |
| 7 Exclusion of neutral waves | `excludeNeutral` | [Neutral.lean](lean/Pipeflow/Neutral.lean) |
| 7 Derivative tests | `Contour.positiveRates` | [ContourRateTest.lean](lean/Pipeflow/ContourRateTest.lean) |
| 7 Strict modal negativity | `negativeOfNoNeutral` | [SpectralReduction.lean](lean/Pipeflow/SpectralReduction.lean) |
| 8 Small axial frequency | `radialSmall` | [RadialEnergy.lean](lean/Pipeflow/RadialEnergy.lean) |
| 8 Maxima and spectral gap | `uniformSpectralEdge` | [SpectralReduction.lean](lean/Pipeflow/SpectralReduction.lean) |
| 8 Half-plane bound | `halfPlaneModes` | [DecayJoinModes.lean](lean/Pipeflow/DecayJoinModes.lean) |
| 8 Stokes problem | `pipeStokes` | [PipeStokes.lean](lean/Pipeflow/PipeStokes.lean) |
| 8 Fourier decomposition | `fourierPipe` | [FourierPipe.lean](lean/Pipeflow/FourierPipe.lean) |
| 8 Common decay estimate | `decayUniform` | [DecayUniform.lean](lean/Pipeflow/DecayUniform.lean) |
| 8 Uniformity in frequency | `uniformResolvent` | [UniformResolvent.lean](lean/Pipeflow/UniformResolvent.lean) |
| 9 Necessary determinant | `EnergyMargin.determinant` | [EnergyMarginDet.lean](lean/Pipeflow/EnergyMarginDet.lean) |
| 2.1 Wall determinant | `hcheck` | [Main.lean](lean/Pipeflow/Main.lean) |
| 3.1 Product signs | `hsign` | [Main.lean](lean/Pipeflow/Main.lean) |
| 6.1, 6.2 Cover and traces | `hboxes` | [Main.lean](lean/Pipeflow/Main.lean) |
| 7.1 Entry sign | `hstart` | [Main.lean](lean/Pipeflow/Main.lean) |
| 7.2 Matrix signs | `hderiv` | [Main.lean](lean/Pipeflow/Main.lean) |
| 7.3 Wall sign | `hwall` | [Main.lean](lean/Pipeflow/Main.lean) |

## Licence

The code is licensed under [Apache-2.0](LICENSE). The paper in `paper/`, including its source, is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Two Lean files adapt [OpenAI mathematics code](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) under Apache-2.0. [AxialFourierWeak](lean/Pipeflow/AxialFourierWeak.lean) and [FourierPipeCircle](lean/Pipeflow/FourierPipeCircle.lean) identify the original files. Mathlib and the separately fetched Eigen headers retain their own licences.
