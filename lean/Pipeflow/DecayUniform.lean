/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoin
import Pipeflow.GearSum

/-! # Uniform decay from the Hilbert direct sum of the pipe generators -/

noncomputable section
namespace Pipeflow
open MeasureTheory Set Modal
open scoped NNReal

/-- Apply the stability criterion once on the Hilbert direct sum to obtain a common bound for all pipes. -/
theorem decayUniform
    (hLP : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)), (∀ g, (0,g) ∈ A → g = 0) →
      Dense {u | ∃ g, (u,g) ∈ A} → ∀ c : ℝ,
      (∀ z : ℂ, c < z.re → ∀ u g, (u,g) ∈ A → (z.re-c)*‖u‖ ≤ ‖z • u - g‖) →
      (∃ τ : ℝ, c < τ ∧ ∀ f, ∃ u, (u, (τ : ℂ) • u - f) ∈ A) →
      ∃ T : ℝ≥0 → H →L[ℂ] H, T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
        (∀ x, Continuous (fun t => T t x)) ∧
        (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) ∧
        (∀ t, ‖T t‖ ≤ Real.exp (c * (t : ℝ))) ∧
        ∀ z : ℂ, c < z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A)
    (hIntegrated : ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ∀ x v, (Continuous v ∧ v 0 = x ∧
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
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → cOne Ω →
      ∀ (f : Scalar Ω) (d : Fin m → Scalar Ω),
      (∀ i, partialOn Ω False i f (d i)) → (f, d) ∈ closure (smoothJets Ω))
    (hs : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ (f : Fin m → Scalar Ω) (g : Scalar Ω),
      (∃ d : Fin m → Scalar Ω, ∀ i, partialOn Ω False i g (d i)) → (∫ x in Ω, g x) = 0 →
      ∃! z, Graph.stokes Ω f g z)
    (hp : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ f : Scalar Ω, ∃! u, ∃ d, Graph.laplace Ω u d (-f))
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (hFourier : ∀ R : ℝ, 0 < R → ∀ P, ∀ u g : Velocity P, Generator R u g → ∀ z : ℂ,
      ∃ U F : ℝ × ℤ → DiscVector, Integrable (fun q => discSize (U q) ^ 2) (frequencyMeasure P) ∧
      Integrable (fun q => discSize (F q) ^ 2) (frequencyMeasure P) ∧
      (∫ q, discSize (U q) ^ 2 ∂frequencyMeasure P) = ‖u‖^2 ∧
      (∫ q, discSize (F q) ^ 2 ∂frequencyMeasure P) = ‖z • u - g‖^2 ∧
      ∀ᵐ q ∂frequencyMeasure P, ForcedMode R q.1 q.2 z (U q) (F q))
    (hStokes : ∀ R : ℝ, 0 < R → ∀ P, ∃ τ : ℝ, 16*(R+1) ≤ τ ∧
      ∃ (K : solenoidalSpace P →L[ℂ] solenoidalSpace P)
        (D : solenoidalSpace P →L[ℂ] Velocity P), Function.Injective K ∧
        (∀ f, τ * ‖K f‖^2 + ‖D f‖^2/R ≤ (inner ℂ (K f) f).re) ∧
        ∀ (u : solenoidalSpace P) (v : Velocity P) (f : solenoidalSpace P),
        (∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
          (∀ i, WeakD True i u.val (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
          d 2 = v ∧ (τ : ℂ) • u - f = helmholtz P ((R⁻¹ : ℝ) • ∑ i, dd i i)) ↔
            K f = u ∧ D f = v) :
    ∀ R : ℝ, 0 < R → ∀ b : ℝ, (∀ a n s, Eigen R a n s → s.re ≤ b) →
      ∀ ω : ℝ, b < ω → ∃ C : ℝ, 1 ≤ C ∧ ∀ P, ∀ u₀ : Velocity P, Solenoidal u₀ →
        (∃! u, Mild R u₀ u) ∧ ∀ u, Mild R u₀ u → ∀ t : ℝ≥0,
          ‖u t‖ ≤ C * Real.exp (ω * (t : ℝ)) * ‖u₀‖ := by
  intro R hR b hb ω hω
  obtain ⟨hnum,hzero⟩ := DecayWork.numerical (b := b) hR (DecayWork.green_of_density density)
    (fun k => DecayWork.scalar_rate hR hb (Modal.green density)
      (Graph.solve_normalized hs hp) (Graph.low_compact rellich k))
  let ω' := (b + ω) / 2
  have hb' : b < ω' := by unfold ω'; linarith only [hω]
  have hω' : ω' < ω := by unfold ω'; linarith only [hω]
  obtain ⟨B,hB,hm⟩ := halfPlaneModes hR hb' hb hnum hzero (modeLimit rellich hs hp _ hR)
  letI (P : Pipe) : CompleteSpace (solenoidalSpace P) := solenoidalComplete P
  have graphs (P : Pipe) : ∃ A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P),
      (∀ u g, (u,g) ∈ A ↔ Generator R u.val g.val) ∧
      (∀ g, (0,g) ∈ A → g = 0) ∧ Dense {u | ∃ g, (u,g) ∈ A} ∧
      ∃ τ : ℝ, 1 < τ ∧ ∀ f, ∃ u, (u, (τ : ℂ) • u - f) ∈ A := by
    obtain ⟨τ,hτ,K,D,hi,he,hS⟩ := hStokes _ hR P
    obtain ⟨A,hA,ha,hd,hr⟩ := pipeGraph hR hτ K D hi he hS
    exact ⟨A,hA,ha,hd,τ,by linarith only [hτ,hR],hr⟩
  choose A hA ha hd honto using graphs
  have hdiss (P : Pipe) (z : ℂ) (hz : 1 < z.re) (u g) (hg : (u,g) ∈ A P) :
      (z.re-1)*‖u‖ ≤ ‖z • u - g‖ := by
    have h := transferModeBound (sub_nonneg.mpr hz.le) zero_le_one
      (hFourier _ hR P _ _ ((hA P _ _).mp hg) z)
      (fun a n v f hf => by
        simpa using dissipativeModes hR (fun n q h => (hnum n q h).1) z a n v f hf)
    rw [one_mul] at h
    exact h
  have hbound (P : Pipe) (z : ℂ) (hz : ω' ≤ z.re) (u g) (hg : (u,g) ∈ A P) :
      ‖u‖ ≤ B * ‖z • u - g‖ := by
    have h := transferModeBound zero_le_one (zero_le_one.trans hB)
      (hFourier _ hR P _ _ ((hA P _ _).mp hg) z)
      (fun a n v f hf => by simpa using hm z hz a n v f hf)
    rw [one_mul] at h
    exact h
  have gen (P : Pipe) [Nontrivial (solenoidalSpace P)] :=
    hLP _ (A P) (ha P) (hd P) 1 (hdiss P) (honto P)
  have hr (P : Pipe) : ∀ z : ℂ, ω' ≤ z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A P := by
    rcases subsingleton_or_nontrivial (solenoidalSpace P) with hsub | hn
    · intro z _ f
      refine ⟨0, ?_⟩
      rw [smul_zero, hsub.elim (0 - f) 0]
      exact (A P).zero_mem
    obtain ⟨_,_,_,_,_,_,hr⟩ := gen P
    exact pipeHalfPlaneRange hB (hbound P) hr
  obtain ⟨C,hC,horbit⟩ := gearSum hLP hIntegrated hGP (fun P => solenoidalSpace P)
    A hω' hB ha hd hdiss hr hbound
  refine ⟨C,hC,?_⟩
  intro P u₀ hu₀
  let x : solenoidalSpace P := ⟨u₀,hu₀⟩
  obtain ⟨v,hv,hdec⟩ := horbit P x
  have uniq (u) (hu : Mild R u₀ u) : u = fun t => (v t).val := by
    let w : ℝ≥0 → solenoidalSpace P := fun t => ⟨u t,hu.2.2.1 t⟩
    suffices w = v from congrArg (fun w : ℝ≥0 → solenoidalSpace P => fun t => (w t).val) this
    rcases subsingleton_or_nontrivial (solenoidalSpace P) with hsub | hn
    · exact Subsingleton.elim _ _
    obtain ⟨T,h₀,hadd,hcont,hder,_,_⟩ := gen P
    have hid := hIntegrated _ (A P) T h₀ hadd hcont hder x
    exact ((hid w).mp ((mild_iff_subspace (hA P) x w).mp hu)).trans ((hid v).mp hv).symm
  refine ⟨⟨_,(mild_iff_subspace (hA P) x v).mpr hv,uniq⟩, ?_⟩
  intro u hu t
  rw [uniq u hu]
  exact hdec t

#print axioms decayUniform

end Pipeflow
