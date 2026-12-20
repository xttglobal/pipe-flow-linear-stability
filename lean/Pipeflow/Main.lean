/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokes
import Pipeflow.Axial
import Pipeflow.AxialFourier
import Pipeflow.DecayUniform
import Pipeflow.SemigroupBook
import Pipeflow.SectorStokes
import Pipeflow.KeldyshBook
import Pipeflow.EnergyCartesian
import Pipeflow.ModalGraph
import Pipeflow.RegularCartesian
import Pipeflow.EnergyMargin
import Pipeflow.SixGerm
import Pipeflow.WavePairings
import Pipeflow.ContourSeparation
import Pipeflow.ContourRateTest
import Pipeflow.Neutral
import Pipeflow.AxisExclusion
import Pipeflow.RadialEnergy

/-! # Linear stability of no-slip pipe flow -/

namespace Pipeflow
open Filter Set Stokes
open Contour RegularCart MeasureTheory EnergyMargin
open scoped ContDiff ENNReal
open scoped NNReal Topology InnerProductSpace

/-- The analytic and certificate hypotheses imply the modal maxima, a strict spectral gap and uniform decay. -/
theorem linearStability
    (maurin : ∀ {d : ℕ}, 0 < d → d < 4 → ∀ Ω : Set (Fin d → ℝ),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → Modal.cone Ω →
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (A : X →L[ℂ] Modal.Scalar Ω), (∃ K : ℝ, ∀ x, A x ∈ Modal.h2Ball Ω (K * ‖x‖)) →
      IsCompactOperator A ∧ ∀ v : ℕ → X, Orthonormal ℂ v → Summable (fun i => ‖A (v i)‖ ^ 2))
    (keldysh : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X], TopologicalSpace.SeparableSpace X →
      ∀ (T H : X →L[ℂ] X), IsCompactOperator T →
      IsCompactOperator H → Function.Injective H →
      (∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) → Modal.finiteOrder H →
      ∀ x, (∀ y ∈ Modal.chainVectors T H, ⟪x, y⟫_ℂ = 0) → x = 0)
    (evans : ∀ (d : ℕ), 0 < d → ∀ (m : ℕ) (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → ∀ ρ : Space d → ℝ, ContDiff ℝ (m+2 : ℕ) ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∀ (A : Fin d → Fin d → Space d → ℝ) (b : Fin d → Space d → ℝ) (c : Space d → ℝ),
      (∀ i j, ContDiffOn ℝ (m+1 : ℕ) (A i j) (closure Ω)) →
      (∀ i, ContDiffOn ℝ (m+1 : ℕ) (b i) (closure Ω)) → ContDiffOn ℝ (m+1 : ℕ) c (closure Ω) →
      (∃ ell : ℝ, 0 < ell ∧ ∀ x ∈ Ω, ∀ ξ : Space d,
        ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j) →
      ∀ (v f : Scalar d) (dv : Fin d → Scalar d),
      v ∈ W Ω 2 0 → (∀ i, dv i ∈ W Ω 2 0) → (∀ i, dv i ∈ partials Ω True i v) →
      f ∈ W Ω 2 m →
      (∀ φ : Scalar d, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, φ x * f x ∂volume.restrict Ω) =
          (∑ i, ∑ j, ∫ x, (A i j x : ℂ) * fderiv ℝ φ x (Pi.single i 1) * dv j x
            ∂volume.restrict Ω) +
          (∑ i, ∫ x, (b i x : ℂ) * φ x * dv i x ∂volume.restrict Ω) +
          ∫ x, (c x : ℂ) * φ x * v x ∂volume.restrict Ω) →
      v ∈ W Ω 2 (m+2))
    (temam : ∀ (d : ℕ), 2 ≤ d → ∀ (m : ℕ), 0 < m → ∀ (q : ℝ≥0∞), 1 < q → q < ⊤ →
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ ρ : Space d → ℝ, ContDiff ℝ (m+2 : ℕ) ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∀ (ν : ℝ), 0 < ν → ∀ (v f w : Fin d → Scalar d) (dv : Fin d → Fin d → Scalar d)
        (p g : Scalar d),
      (∀ j, v j ∈ W Ω q 0) → (∀ i j, dv i j ∈ W Ω q 0) → p ∈ W Ω q 0 →
      (∀ i j, dv i j ∈ partials Ω False i (v j)) →
      (∀ j, w j ∈ W Ω q (m+2)) →
      (∀ i j, ∃ dw ∈ W Ω q (m+1), dw ∈ partials Ω False i (w j) ∧
        dv i j - dw ∈ partials Ω True i (v j - w j)) →
      (∀ j, f j ∈ W Ω q m) → g ∈ W Ω q (m+1) →
      (∀ᵐ x ∂volume.restrict Ω, ∑ i, dv i i x = g x) →
      (∀ j (φ : Scalar d), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, φ x * f j x ∂volume.restrict Ω) =
          ν * (∑ i, ∫ x, fderiv ℝ φ x (Pi.single i 1) * dv i j x ∂volume.restrict Ω) -
            ∫ x, fderiv ℝ φ x (Pi.single j 1) * p x ∂volume.restrict Ω) →
      (∀ j, v j ∈ W Ω q (m+2)) ∧ p ∈ W Ω q (m+1))
    (stein : ∀ (d : ℕ), 0 < d → ∀ (Ω : Set (Space d)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → ∀ ρ : Space d → ℝ, ContDiff ℝ 1 ρ → Ω = {x | ρ x < 0} →
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
      ∃ E : Scalar d → Scalar d, ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ (k : ℕ) (f : Scalar d),
        f ∈ W Ω q k → E f ∈ W univ q k ∧ E f =ᵐ[volume.restrict Ω] f)
    (sobolev : ∀ (d : ℕ), 0 < d → ∀ (q : ℝ≥0∞), 1 ≤ q → q < ⊤ →
      ∀ (m j : ℕ), (d : ℝ≥0∞) < m * q → ∀ f ∈ W (univ : Set (Space d)) q (m+j),
        ∃ g, ContDiff ℝ j g ∧ g =ᵐ[volume] f)
    (whitney : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Even f →
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t, f t = g (t ^ 2))
    (hcheck : ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∀ a t : ℝ,
      ((a = 0 ∧ t ∈ Icc (-1/2000:ℝ) (1-578/100/81)) ∨
        (a ∈ Icc (0:ℝ) (endpoint n) ∧ t = -1/2000)) →
      (EnergyMargin.wall n a t).det ≠ 0 ∧ ∀ j, Summable (fun k => (unitRow n a t j k).a) ∧
        Summable (fun k => (unitRow n a t j k).next) ∧
        Summable (fun k => (unitRow n a t j k).c) ∧
        Summable (fun k => (unitRow n a t j k).d))
    (hcount : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      ∀ T : E →L[ℂ] E, IsCompactOperator T → (spectrum ℂ T).Countable)
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (hs : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → Modal.cOneOne Ω → ∀ (f : Fin m → Modal.Scalar Ω) (g : Modal.Scalar Ω),
      (∃ d : Fin m → Modal.Scalar Ω, ∀ i, Modal.partialOn Ω False i g (d i)) → (∫ x in Ω, g x) = 0 →
      ∃! z, Graph.stokes Ω f g z)
    (hp : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → Modal.cOneOne Ω → ∀ f : Modal.Scalar Ω, ∃! u, ∃ d, Graph.laplace Ω u d (-f))
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → Modal.cOne Ω →
      ∀ (f : Modal.Scalar Ω) (d : Fin m → Modal.Scalar Ω),
      (∀ i, Modal.partialOn Ω False i f (d i)) → (f, d) ∈ closure (Modal.smoothJets Ω))
    (hsign : ∀ y b w σ lam : ℝ, 0 < y → y ≤ 5/8 → 0 ≤ b → b ≤ 15 →
      0 ≤ w → w ≤ 1 → (σ = 1 ∨ σ = -1) → 0 ≤ lam → lam ≤ 56 →
      (y = 5/8 ∨ lam = 56) → ∀ A B C D,
      EndColumn y b w σ lam 1 0 A → EndColumn y b w σ lam 0 1 B →
      EndColumn y b w σ 0 1 0 C → EndColumn y b w σ 0 0 1 D →
      ProductSigns (endAllowance y) A B C D)
    (hCC : ∀ d : ℕ, 1 ≤ d → ∀ τ ρ : ℝ, 0 < ρ →
      ∀ B : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), AnalyticOnNhd ℂ B (Metric.ball (τ:ℂ) ρ) →
      ∀ (μ : ℂ) (v : Fin d → ℂ), v ≠ 0 → B τ v = μ • v →
      (∀ k : ℕ, 0 < k → ∀ w, B τ w = (μ + k) • w → w = 0) →
      ∃ P : ℂ → Fin d → ℂ, AnalyticOnNhd ℂ P (Metric.ball (τ:ℂ) ρ) ∧ P τ = v ∧
        ∀ t : ℝ, 0 < |t-τ| → |t-τ| < ρ →
          ∃ y, HasDerivAt (fun r : ℝ => ((|r-τ|:ℝ):ℂ)^μ • P r) y t ∧
            (t-τ) • y = B t (((|t-τ|:ℝ):ℂ)^μ • P t))
    (hTeschl : ∀ d : ℕ, 1 ≤ d → ∀ D : Set ℂ, IsOpen D → IsSimplyConnected D →
      ∀ (A : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (b : ℂ → Fin d → ℂ),
      AnalyticOnNhd ℂ A D → AnalyticOnNhd ℂ b D →
      ∀ z₀ ∈ D, ∀ u₀ : Fin d → ℂ, ∃ w : ℂ → Fin d → ℂ,
        w z₀ = u₀ ∧ (∀ z ∈ D, HasDerivAt w (A z (w z) + b z) z) ∧
        ∀ v : ℂ → Fin d → ℂ, v z₀ = u₀ →
          (∀ z ∈ D, HasDerivAt v (A z (v z) + b z) z) → EqOn v w D)
    (hboxes : ∃ boxes : Fin 37554 → ParameterBox,
      (∀ (n : ℕ) (l κ c w u A : ℝ), 1 ≤ n → n ≤ 35 → 0 < l →
        5764607523034235/576460752303423488 ≤ κ → κ ≤ 10000 → 81*l < κ →
        l^3 ≤ κ → l*dissipation l n ≤ κ → (n:ℝ) ≤ w → 0 ≤ u →
        A = 4*κ + 4*l^2*w/n → (n:ℝ)*w^2 ≤ κ+u*w → (dirichletSq n+l^2)*u ≤ A →
        (n:ℝ)^2*dirichletSq n ≤ ((n:ℝ)^2+l^2)*w^2 →
        -2/(n:ℝ)^2 - u*w/(n*κ) ≤ c → c ≤ 1 + (if n = 1 then 1/16 else 0) + u*w/(n*κ) →
        (0 < speedDistance c → κ*speedDistance c*u ≤ A + (l/n)*Real.sqrt (A*u)) →
        ∃ i, (boxes i).contains n κ (l^2) c) ∧
      (∀ i (n : ℕ) (l κ c : ℝ), 0 ≤ l → (boxes i).contains n κ (l^2) c →
        ∀ v ∈ regularPlane n l κ c ∩ wallPlane n l κ c, v = 0))
    (hstart : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → n ≤ 6 → 0 < κ →
      ∀ a ∈ Ioo 0 (Contour.join n l),
        l^2*a ∈ Icc 0 (49-(n:ℝ)^2) → Real.sqrt κ*a ∈ Icc (0:ℝ) 28 →
        |κ*(1-c)*a| ≤ 784 →
        ((3 ≤ kSq n l ∧
          (l^2*a = 49-(n:ℝ)^2 ∨ Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784)) ∨
         (kSq n l < 3 ∧ n = 1 ∧ l^2*a ≤ 3/4 ∧
          (Real.sqrt κ*a = 28 ∨ |κ*(1-c)*a| = 784))) →
        ∀ q : ℂ → SixState,
          (∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) →
          (∃ F : ℂ → SixState, AnalyticAt ℂ F 0 ∧
            ∀ᶠ x in 𝓝 (0:ℂ), 0 < x.re → q x = (Complex.sqrt x)^n • F x) →
          q (path n l a) ≠ 0 → 0 < first n l κ c q a)
    (hderiv : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ → |c| ≤ 3 →
      (∀ t ∈ Ioc 0 (Contour.join n l),
        (49 ≤ mSq n l t ∨ 28 ≤ Real.sqrt κ*t ∨ 784 ≤ |κ*(1-c)*t|) →
        ∀ u v : SixState, u ≠ 0 → SixAt n l κ c (path n l t) u v →
        ((∃ a ∈ Ico 0 t, 49 ≤ mSq n l a ∨ 28 ≤ Real.sqrt κ*a ∨ 784 ≤ |κ*(1-c)*a|) →
          0 < firstMatrix n l κ c t false u v) ∧
        (t < Contour.join n l → 0 < firstMatrix n l κ c t true u v)) ∧
      (∀ y ∈ Ioc 0 (1-Contour.join n l), lambda κ c y ≤ 128 →
        (∀ s ∈ Icc 0 (1-Contour.join n l), lambda κ c s ≤ 128 → s ≤ y) →
        ∀ t ∈ Icc (Contour.join n l) (1-y),
          ∀ u v : SixState, u ≠ 0 → SixAt n l κ c (path n l t) u v →
          (Contour.join n l < t → 0 < secondMatrix n l κ c t false u v) ∧
          (t < 1-y → 0 < secondMatrix n l κ c t true u v)))
    (hwall : ∀ (n : ℕ) (l κ c : ℝ), 0 < l → 1 ≤ n → 10000 ≤ κ →
      (Real.sqrt (kSq n l))^3 < (189/100:ℝ)^3 * κ → |c| ≤ 3 →
      ∀ y ∈ Ioc 0 (1-Contour.join n l), lambda κ c y ≤ 128 →
        (y = 1-Contour.join n l ∨ lambda κ c y = 128) →
        35 < lambda κ c y → (kSq n l < 3 → 49 < lambda κ c y) →
        Real.sqrt (kSq n l)*y < 49 →
        ∀ q : ℂ → SixState,
          (∀ x : ℂ, 0 < x.re → ∃ v, HasDerivAt q v x ∧ SixAt n l κ c x (q x) v) →
          q 1 0 = 0 → q 1 2 = 0 → q 1 5 = 0 →
          q (path n l (1-y)) ≠ 0 → second n l κ c q (1-y) < 0)
    (hRange : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      (B : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ B → g = 0) →
      (∀ r : ℝ, 0 < r → ∀ u g, (u,g) ∈ B → r*‖u‖ ≤ ‖(r : ℂ) • u - g‖) →
      ((∃ r : ℝ, 0 < r ∧ ∀ f, ∃ u, (u, (r : ℂ) • u - f) ∈ B) ↔
        ∀ r : ℝ, 0 < r → ∀ f, ∃ u, (u, (r : ℂ) • u - f) ∈ B) ∧
      ((∃ r : ℝ, 0 < r ∧ ∀ f, ∃ u, (u, (r : ℂ) • u - f) ∈ B) →
        ∀ r : ℝ, 0 < r → ∃ R : H →L[ℂ] H, ∀ f u, R f = u ↔ (u, (r : ℂ) • u - f) ∈ B))
    (hGen : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (c : ℝ) (A : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ A → g = 0) → List.TFAE [
      (∃ T : ℝ≥0 → H →L[ℂ] H, T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
        (∀ x, Continuous (fun t => T t x)) ∧
        (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) ∧
        ∀ t, ‖T t‖ ≤ Real.exp (c * (t : ℝ))),
      (IsClosed (A : Set (H × H)) ∧ Dense {u | ∃ g, (u,g) ∈ A} ∧
        ∀ r : ℝ, c < r → ∃ R : H →L[ℂ] H,
          (∀ f u, R f = u ↔ (u, (r : ℂ) • u - f) ∈ A) ∧ ‖((r-c : ℝ) : ℂ) • R‖ ≤ 1),
      (IsClosed (A : Set (H × H)) ∧ Dense {u | ∃ g, (u,g) ∈ A} ∧
        ∀ z : ℂ, c < z.re → ∃ R : H →L[ℂ] H,
          (∀ f u, R f = u ↔ (u, z • u - f) ∈ A) ∧ ‖R‖ ≤ 1 / (z.re-c))])
    (hOrbit : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ∀ x v, (Continuous v ∧
        ∀ t : ℝ≥0, ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A) ↔
          v = fun t => T t x)
    (hGP : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ((∃ M c : ℝ, 1 ≤ M ∧ c < 0 ∧ ∀ t, ‖T t‖ ≤ M * Real.exp (c * (t : ℝ))) ↔
        ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 0 < z.re →
          (∀ f, ∃ u, (u, z • u - f) ∈ A) ∧
          ∀ u g, (u,g) ∈ A → ‖u‖ ≤ B * ‖z • u - g‖))
    (brezis : ∀ Ω : Set Point, IsOpen Ω → boundaryClass 1 Ω →
      ∀ (u : fields .infinite Ω) (d : Fin 3 → fields .infinite Ω),
        (∀ i, weak .infinite Ω True i u (d i)) ↔
          (u,d) ∈ closure (jets .infinite Ω (volume.restrict Ω)))
    (sohr : ∀ Ω : Set Point, IsOpen Ω → IsConnected Ω → Ω ≠ univ → uniformC2 Ω →
      ∃ H : Submodule ℂ (fields .infinite Ω), IsClosed (H : Set (fields .infinite Ω)) ∧
        (∀ g, g ∈ Hᗮ ↔ localPotential Ω g) ∧
        ∃ A : Submodule ℂ (H × H),
          (∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ) ∧
          (∀ g, (0,g) ∈ A → g = 0) ∧
          (∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re) ∧
          ∀ u g, (u,g) ∈ A →
            ∃ (d : Fin 3 → fields .infinite Ω) (dd : Fin 3 → Fin 3 → fields .infinite Ω),
              (u.val,d) ∈ closure (divFreeJets .infinite Ω (volume.restrict Ω)) ∧
              (∀ i j, weak .infinite Ω False j (d i) (dd i j)) ∧
              ∀ v : H, ⟪v,g⟫_ℂ = -⟪v.val,∑ i, dd i i⟫_ℂ)
    (taylorI : ∀ (L : ℝ) (hL : 0 < L) (Ω : Set Point),
      IsOpen Ω → IsConnected Ω → boundaryClass ∞ Ω →
      (∀ x, x + Pi.single 2 L ∈ Ω ↔ x ∈ Ω) →
      (∃ C : ℝ, ∀ x ∈ Ω, |x 0| ≤ C ∧ |x 1| ≤ C) →
      ∀ (u : fields (.periodic L hL) Ω) (d : Fin 3 → fields (.periodic L hL) Ω),
        (∀ i, weak (.periodic L hL) Ω True i u (d i)) ↔
          (u,d) ∈ closure (jets (.periodic L hL) Ω (volume.restrict (zone (.periodic L hL) Ω))))
    (taylorIII : ∀ (L : ℝ) (hL : 0 < L) (Ω : Set Point),
      IsOpen Ω → IsConnected Ω → boundaryClass ∞ Ω →
      (∀ x, x + Pi.single 2 L ∈ Ω ↔ x ∈ Ω) →
      (∃ C : ℝ, ∀ x ∈ Ω, |x 0| ≤ C ∧ |x 1| ≤ C) →
      ∀ H : Submodule ℂ (fields (.periodic L hL) Ω),
        (∀ u, u ∈ H ↔ ∀ g, potential (.periodic L hL) Ω g → ⟪g,u⟫_ℂ = 0) →
        ∃ A : Submodule ℂ (H × H),
          (∀ u g, (u,g) ∈ A ↔ ∀ v h, (v,h) ∈ A → ⟪v,g⟫_ℂ = ⟪h,u⟫_ℂ) ∧
          (∀ g, (0,g) ∈ A → g = 0) ∧
          (∀ u g, (u,g) ∈ A → 0 ≤ (⟪u,g⟫_ℂ).re) ∧
          ∀ u g, (u,g) ∈ A →
            ∃ (d : Fin 3 → fields (.periodic L hL) Ω)
              (dd : Fin 3 → Fin 3 → fields (.periodic L hL) Ω),
              (u.val,d) ∈ closure (divFreeJets (.periodic L hL) Ω
                (volume.restrict (zone (.periodic L hL) Ω))) ∧
              (∀ i j, weak (.periodic L hL) Ω False j (d i) (dd i j)) ∧
              ∀ v : H, ⟪v,g⟫_ℂ = -⟪v.val,∑ i, dd i i⟫_ℂ) :
    LinearStability := by
  have hStokes := pipeStokes brezis sohr taylorI taylorIII
  have hFourier := fourierPipe rellich (FourierPipe.axialReduction FourierPipe.axialFourier)
  have hdecay := decayUniform (bookLP hRange hGen) (bookIntegrated hOrbit) hGP
    density hs hp rellich hFourier hStokes
  have hregular : ∀ R : ℝ, 0 < R → ∀ a n s, Eigen R a n s → RadialEigen R a n s :=
    fun _ hR _ _ _ hs => regularCartesian evans temam stein sobolev whitney hR hs
  have hne := sectorExistence rellich hs hp density maurin (keldyshBook keldysh)
  have hbase := energyMargin hregular hcheck (Modal.green density)
    (energyCartesian evans temam stein sobolev whitney) (Graph.low_compact rellich)
    (Graph.principal_bijective (Graph.solve_normalized hs hp))
  have hnum : ∀ R : ℝ, 0 < R → ∀ a n s, Eigen R a n s →
        s.re ≤ 1 - dissipation a n / R ∧ |s.im| ≤ |a| + 1 := fun R hR a n s hs =>
    radialRange hR (hregular R hR a n s hs)
  have hzero : ∀ R : ℝ, 0 < R → ∀ n s, Eigen R 0 n s → s.re < 0 :=
    fun R hR n s hs => radialZero hR (hregular R hR 0 n s hs)
  have hcont : ∀ (n : ℕ) (l κ c : ℝ), 1 ≤ n → 0 < l → 0 < κ → ∀ Y Ω W,
      SixMode n l κ c Y Ω W → ∃ q, ContinuedSix n l κ c Y Ω W q :=
    fun _ _ _ _ hn hl hk _ _ _ hm => globalSix hTeschl hn hl hk hm (sixGerm hCC hn hm)
  have hlarge : ∀ (n : ℕ) (l κ c : ℝ), 1 ≤ n → 0 < l → 10000 ≤ κ →
      (Real.sqrt ((n:ℝ)^2 + l^2))^3 < (189/100 : ℝ)^3 * κ → |c| ≤ 3 →
      ∀ Y Ω W q, SixMode n l κ c Y Ω W → ContinuedSix n l κ c Y Ω W q → False := by
    intro n l κ c hn hl hk hw hc Y Ω W q hm hq
    exact contourSeparation hstart (positiveRates hderiv) hwall hl hn hk hw hc hm ⟨q, hq⟩
  obtain ⟨hgraph, hclosed, hpersist₀⟩ := modalGraphsAll hcount rellich hs hp density
  have hpersist := fun r (hr : 1 < r) => hpersist₀ r (zero_lt_one.trans hr)
  have hneg := negativeOfNoNeutral hnum hzero hgraph hpersist
    (excludeNeutral hnum hregular hbase (axisExclusion hsign) wavePairings hcont hboxes hlarge)
  intro R hR
  obtain ⟨hmax, hlub, hgap⟩ := uniformSpectralEdge hR (hne R hR)
    (fun a n => fixedClosed (hgraph a n R R hR)) (hnum R hR) (hneg R hR)
    (fun a s hs => radialSmall hR (hregular R hR a 0 s hs)) (hclosed R hR)
  refine ⟨hmax, hlub, hgap, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hdecay R hR (M R) (fun _ _ _ => re_le_edge hmax hlub)
    (M R / 2) (by linarith only [hgap])
  refine ⟨C, hC, fun P u₀ hu₀ => ⟨(hbound P u₀ hu₀).1, ?_⟩⟩
  intro u hu t
  rw [← div_mul_eq_mul_div]
  exact (hbound P u₀ hu₀).2 u hu t

end Pipeflow
