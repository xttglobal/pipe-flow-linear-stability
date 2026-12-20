/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialBase
import Pipeflow.ModalExistGreen
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Simultaneous weak identities for almost every frequency -/

namespace Pipeflow.FourierPipe
open MeasureTheory Set TopologicalSpace Modal
open scoped ContDiff InnerProductSpace

/-- A countable subcover of the failures allows a common exceptional set. -/
lemma simultaneous {ι X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {μ : Measure ℝ} (u : ℝ → X) (p : ι → X → Prop)
    (hc : ∀ i, IsClosed {x | p i x}) (h : ∀ i, ∀ᵐ a ∂μ, p i (u a)) :
    ∀ᵐ a ∂μ, ∀ i, p i (u a) := by
  let B (i : ι) := {x | p i x}ᶜ
  obtain ⟨s,hs,he⟩ := isOpen_iUnion_countable B (fun i => (hc i).isOpen_compl)
  have hall : ∀ᵐ a ∂μ, ∀ i ∈ s, p i (u a) := (ae_ball_iff hs).mpr fun i _ => h i
  filter_upwards [hall] with a ha i
  by_contra hn
  have hu : u a ∈ ⋃ j, B j := mem_iUnion.mpr ⟨i,hn⟩
  rw [← he] at hu
  obtain ⟨j,hj,hb⟩ := mem_iUnion₂.mp hu
  exact hb (ha j hj)

lemma test_vector {φ : DiscPoint → ℂ} (h : Continuous φ) :
    ∃ p : DiscScalar, ∀ᵐ x ∂discMeasure, star (p x) = φ x := by
  let hm := onDisc h.star
  refine ⟨hm.toLp _,?_⟩
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx,star_star]

variable {μ : Measure ℝ}

lemma simultaneous_test (u : ℝ → DiscScalar)
    (h : ∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ unitDisc → ∀ᵐ a ∂μ, test φ (u a) = 0) :
    ∀ᵐ a ∂μ, u a = 0 := by
  letI := discFinite
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let T := {φ : DiscPoint → ℂ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ unitDisc}
  have he : ∀ᵐ a ∂μ, ∀ φ : T, test φ.val (u a) = 0 := by
    apply simultaneous u (fun φ : T => fun x => test φ.val x = 0)
    · intro φ
      obtain ⟨p,hp⟩ := test_vector φ.property.1.continuous
      simp_rw [← inner_test hp]
      exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    · exact fun φ => h φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  filter_upwards [he] with a ha
  exact test_detect (fun φ hd hk hs => ha ⟨φ,hd,hk,hs⟩)

lemma simultaneous_derivative (u v : ℝ → DiscScalar) (w : Prop) (i : Fin 2)
    (h : ∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (w ∨ tsupport φ ⊆ unitDisc) → ∀ᵐ a ∂μ, test φ (v a) =
        -test (fun x => fderiv ℝ φ x (Pi.single i 1)) (u a)) :
    ∀ᵐ a ∂μ, DiscD w i (u a) (v a) := by
  letI := discFinite
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let T := {φ : DiscPoint → ℂ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (w ∨ tsupport φ ⊆ unitDisc)}
  let p (φ : T) (y : DiscScalar × DiscScalar) :=
    test φ.val y.2 = -test (fun x => fderiv ℝ φ.val x (Pi.single i 1)) y.1
  have hc (φ : T) : IsClosed {y | p φ y} := by
    obtain ⟨f,hf⟩ := test_vector φ.property.1.continuous
    obtain ⟨g,hg⟩ := test_vector (dcont φ.property.1 (Pi.single i 1))
    unfold p
    simp_rw [← inner_test hf, ← inner_test hg]
    exact isClosed_eq (continuous_const.inner continuous_snd)
      (continuous_const.inner continuous_fst).neg
  have he := simultaneous (μ := μ) (fun a => (u a,v a)) p hc
    (fun φ => h φ.val φ.property.1 φ.property.2.1 φ.property.2.2)
  filter_upwards [he] with a ha
  exact fun φ hd hk hs => ha ⟨φ,hd,hk,hs⟩

end Pipeflow.FourierPipe
