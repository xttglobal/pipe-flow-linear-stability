/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The weak derivative as a closed linear condition on two disc fields -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Set ComplexConjugate
open scoped ContDiff

lemma discOpen : IsOpen unitDisc :=
  isOpen_lt (by fun_prop : Continuous fun x : DiscPoint => x 0 ^ 2 + x 1 ^ 2) continuous_const

lemma inDisc : ∀ᵐ x ∂discMeasure, x ∈ unitDisc :=
  ae_restrict_mem discOpen.measurableSet

lemma coordBound {x : DiscPoint} (hx : x ∈ unitDisc) (i : Fin 2) : |x i| ≤ 1 := by
  change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
  apply abs_le_of_sq_le_sq _ zero_le_one
  fin_cases i
  · change x 0 ^ 2 ≤ 1 ^ 2
    linarith [sq_nonneg (x 1)]
  · change x 1 ^ 2 ≤ 1 ^ 2
    linarith [sq_nonneg (x 0)]

instance : IsFiniteMeasure discMeasure := by
  have hu : unitDisc ⊆ Icc (fun _ => -1) (fun _ => 1) :=
    fun _ hx => ⟨fun i => (abs_le.mp (coordBound hx i)).1,
      fun i => (abs_le.mp (coordBound hx i)).2⟩
  exact isFiniteMeasure_restrict.mpr
    ((measure_mono hu).trans_lt (isCompact_Icc.measure_lt_top (μ := volume))).ne

variable {φ : DiscPoint → ℂ}

def test (h : Continuous φ) (k : HasCompactSupport φ) : DiscScalar →L[ℂ] ℂ :=
  let hg : MemLp (conj ∘ φ) 2 discMeasure :=
    (continuous_star.comp h).memLp_of_hasCompactSupport (k.comp_left (star_zero ℂ))
  innerSL ℂ (hg.toLp _)

lemma test_apply (h : Continuous φ) (k : HasCompactSupport φ) (f : DiscScalar) :
    test h k f = ∫ x, φ x * f x ∂discMeasure := by
  unfold test
  dsimp only
  rw [innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  have hg : MemLp (conj ∘ φ) 2 discMeasure :=
    (continuous_star.comp h).memLp_of_hasCompactSupport (k.comp_left (star_zero ℂ))
  filter_upwards [hg.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, hx, Function.comp_apply, starRingEnd_self_apply, mul_comm]

def DT (i : Fin 2) (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : DiscScalar →L[ℂ] ℂ :=
  test ((h.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
    (k.fderiv_apply ℝ (Pi.single i 1))

variable {w : Prop} {i : Fin 2} {f g f' g' : DiscScalar}

lemma weak_iff : DiscD w i f g ↔
    ∀ (φ : DiscPoint → ℂ) (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ),
      (w ∨ tsupport φ ⊆ unitDisc) → test h.continuous k g = -DT i h k f := by
  simp only [DiscD, DT, test_apply]

lemma weak_zero : DiscD w i 0 0 := by
  simp [weak_iff]

lemma weak_add (h : DiscD w i f g) (h' : DiscD w i f' g') : DiscD w i (f + f') (g + g') := by
  rw [weak_iff] at *
  intro φ hd k hw
  rw [map_add, map_add, h φ hd k hw, h' φ hd k hw, neg_add]

lemma weak_smul (c : ℂ) (h : DiscD w i f g) : DiscD w i (c • f) (c • g) := by
  rw [weak_iff] at *
  intro φ hd k hw
  rw [map_smul, map_smul, h φ hd k hw, smul_neg]

lemma weak_interior (h : DiscD True i f g) : DiscD False i f g :=
  fun φ hd k _ => h φ hd k (Or.inl trivial)

lemma weak_closed {X : Type} [TopologicalSpace X] {F G : X → DiscScalar}
    (hF : Continuous F) (hG : Continuous G) :
    IsClosed {x | DiscD w i (F x) (G x)} := by
  simp only [weak_iff, setOf_forall]
  exact isClosed_iInter fun φ => isClosed_iInter fun h => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_eq ((test h.continuous k).continuous.comp hG)
      (((DT i h k).continuous.comp hF).neg)

lemma weak_unique (h : DiscD w i f g) (hf : f = 0) : g = 0 := by
  subst f
  have he : ∀ᵐ x ∂discMeasure, x ∈ unitDisc → g x = 0 := by
    have hi := ((Lp.memLp g).integrable (by norm_num)).locallyIntegrable
    apply discOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn _)
    intro ψ hψ k hk
    have hh := weak_iff.mp h (Complex.ofReal ∘ ψ)
      (Complex.ofRealCLM.contDiff.comp hψ) (k.comp_left Complex.ofReal_zero)
      (Or.inr ((tsupport_comp_subset Complex.ofReal_zero ψ).trans hk))
    rw [test_apply, map_zero, neg_zero] at hh
    simpa only [Function.comp_apply, Complex.real_smul] using hh
  apply Lp.ext
  filter_upwards [inDisc, he, Lp.coeFn_zero ℂ 2 discMeasure] with x hx hy hz
  exact (hy hx).trans hz.symm

end Pipeflow.Graph
