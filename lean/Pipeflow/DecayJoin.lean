/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.UniformResolvent
import Pipeflow.DecayJoinRange
import Pipeflow.DecayJoinNumerical
import Pipeflow.ModeLimit
import Mathlib.Topology.Order.Monotone

/-! # A decay constant common to the line and all periods -/

noncomputable section
namespace Pipeflow
open MeasureTheory Set Modal
open scoped NNReal

/-- Take the best resolvent constant on a single pipe. It is positive
on nonzero spaces and no larger than the uniform modal constant. -/
private lemma bestPipeBound {P : Pipe} [Nontrivial (solenoidalSpace P)]
    {A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P)} {ω B : ℝ}
    (ha : ∀ g, (0,g) ∈ A → g = 0)
    (hr : ∀ z : ℂ, ω ≤ z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A)
    (hB : 1 ≤ B)
    (hb : ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ A → ‖u‖ ≤ B * ‖z • u - g‖) :
    ∃ b : ℝ, 0 < b ∧ b ≤ B ∧ IsLeast {d : ℝ | 0 ≤ d ∧
      ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ A → ‖u‖ ≤ d * ‖z • u - g‖} b := by
  let S := {d : ℝ | 0 ≤ d ∧
    ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ A → ‖u‖ ≤ d * ‖z • u - g‖}
  have hc : IsClosed S := by
    simp only [S, setOf_and, setOf_forall]
    refine isClosed_Ici.inter (isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_iInter fun u => isClosed_iInter fun g => isClosed_iInter fun _ => ?_)
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  have hm : B ∈ S := ⟨zero_le_one.trans hB,hb⟩
  have hl := hc.isLeast_csInf ⟨B,hm⟩ ⟨0,fun _ h => h.1⟩
  refine ⟨sInf S, ?_, hl.2 hm, hl⟩
  obtain ⟨y,hy⟩ := exists_ne (0 : solenoidalSpace P)
  obtain ⟨u,hu⟩ := hr (ω:ℂ) le_rfl y
  have hn : u ≠ 0 := by
    rintro rfl
    simpa [hy] using ha _ hu
  by_contra! h
  exact (norm_pos_iff.mpr hn).not_ge
    ((hl.1.2 (ω:ℂ) le_rfl _ _ hu).trans (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))

/-- Deduce uniform decay from the disc estimates and the stationary Stokes problem. -/
theorem decayJoin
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
    (hGear : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
      (A : Submodule ℂ (H × H)) (T : ℝ≥0 → H →L[ℂ] H), T 0 = 1 →
      (∀ s t, T (s+t) = T s * T t) → (∀ x, Continuous (fun t => T t x)) →
      (∀ x y, (x,y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t.toNNReal x) y (Ici 0) 0) →
      ∀ M c ω b : ℝ, 1 ≤ M → ω < c → 0 < b →
      (∀ t, ‖T t‖ ≤ M * Real.exp (c * (t : ℝ))) →
      (∀ z : ℂ, ω ≤ z.re → ∀ f, ∃ u, (u, z • u - f) ∈ A) →
      IsLeast {d : ℝ | 0 ≤ d ∧
        ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ A → ‖u‖ ≤ d * ‖z • u - g‖} b →
      ∀ t, ‖T t‖ ≤ M * (1 + 2 * M * (c - ω) * b) * Real.exp (ω * (t : ℝ)))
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
  obtain ⟨B,hB,hm⟩ := halfPlaneModes hR hω hb hnum hzero (modeLimit rellich hs hp _ hR)
  let c := max 1 ω + 1
  have hc : 1 ≤ c := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hωc : ω < c := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hB0 := zero_le_one.trans hB
  have hd := sub_pos.mpr hωc
  let C := 1 + 2 * (c-ω) * B
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hC,?_⟩
  intro P
  letI := solenoidalComplete P
  obtain ⟨τ,hτ,K,D,hi,he,hs⟩ := hStokes _ hR P
  obtain ⟨A,hA,ha,hden,honto⟩ := pipeGraph hR hτ K D hi he hs
  rcases subsingleton_or_nontrivial (solenoidalSpace P) with hsub | hn
  · have hz (u : Velocity P) (hu : Solenoidal u) : u = 0 :=
      congrArg Subtype.val (hsub.elim (⟨u,hu⟩ : solenoidalSpace P) 0)
    have hg : Generator R (0 : Velocity P) 0 := (hA 0 0).mp A.zero_mem
    intro u₀ hu₀
    rw [hz _ hu₀]
    have hsol : Mild R (0 : Velocity P) (fun _ => 0) :=
      ⟨continuous_const,rfl,fun _ => hg.1,fun _ => by simpa using hg⟩
    have eq (u) (h : Mild R (0 : Velocity P) u) (t) := hz _ (h.2.2.1 t)
    refine ⟨⟨_,hsol,fun u h => funext (eq u h)⟩, fun u h t => ?_⟩
    simp [eq u h t]
  have hdiss (z : ℂ) (hz : 1 < z.re) (u g) (hg : (u,g) ∈ A) :
      (z.re-1)*‖u‖ ≤ ‖z • u - g‖ := by
    have h := transferModeBound (sub_nonneg.mpr hz.le) zero_le_one
      (hFourier _ hR P _ _ ((hA _ _).mp hg) z)
      (fun a n v f hf => by
        simpa using dissipativeModes hR (fun n q h => (hnum n q h).1) z a n v f hf)
    rw [one_mul] at h
    exact h
  obtain ⟨T,h₀,hadd,hcont,hder,hgrowth,hr⟩ := hLP _ A ha hden 1 hdiss
    ⟨τ,by linarith,honto⟩
  have hbound (z : ℂ) (hz : ω ≤ z.re) (u g) (hg : (u,g) ∈ A) :
      ‖u‖ ≤ B * ‖z • u - g‖ := by
    have h := transferModeBound zero_le_one hB0 (hFourier _ hR P _ _ ((hA _ _).mp hg) z)
      (fun a n v f hf => by simpa using hm z hz a n v f hf)
    rw [one_mul] at h
    exact h
  have hr' := pipeHalfPlaneRange hB hbound hr
  obtain ⟨d,hpos,hdB,hopt⟩ := bestPipeBound ha hr' hB hbound
  have hgrowth' (t : ℝ≥0) : ‖T t‖ ≤ 1 * Real.exp (c * (t : ℝ)) := by
    rw [one_mul]
    exact (hgrowth t).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc t.coe_nonneg))
  have hg := hGear _ A T h₀ hadd hcont hder 1 c ω d le_rfl hωc hpos hgrowth' hr' hopt
  refine decayFromOrbit hA T (hIntegrated _ A T h₀ hadd hcont hder) ?_
  intro t
  specialize hg t
  simp only [one_mul,mul_one] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hdB (by positivity : 0 ≤ 2 * (c-ω))) _)
    (Real.exp_pos _).le)

end Pipeflow
