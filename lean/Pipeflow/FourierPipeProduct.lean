/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinFourier
import Pipeflow.FourierPipeCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Parseval for the two successive transforms. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal

def axialMeasure : Pipe → Measure ℝ
  | .infinite => volume
  | .periodic L _ => Measure.map (fun j : ℤ => 2 * Real.pi * j / L) Measure.count

lemma frequency_prod (P : Pipe) :
    frequencyMeasure P = (axialMeasure P).prod Measure.count := by
  cases P with
  | infinite => rfl
  | periodic L _ =>
    have he : (Measure.count : Measure (ℤ × ℤ)) = Measure.count.prod Measure.count := by
      apply Measure.ext_of_singleton
      rintro ⟨x,y⟩
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
      simp
    unfold frequencyMeasure axialMeasure
    have h := Measure.map_prod_map (Measure.count : Measure ℤ) (Measure.count : Measure ℤ)
      (measurable_of_countable (fun j : ℤ => 2 * Real.pi * j / L)) measurable_id
    rw [Measure.map_id] at h
    rw [he]
    exact h.symm

lemma count_integrable (u : Vel) :
    Integrable (fun n => ‖project n u‖ ^ 2) Measure.count :=
  integrable_count_iff.mpr (angular_parseval u).summable.norm

lemma count_integral (u : Vel) :
    (∫ n, ‖project n u‖ ^ 2 ∂Measure.count) = ‖u‖ ^ 2 := by
  rw [integral_countable (count_integrable u)]
  simpa [Measure.real] using (angular_parseval u).tsum_eq

lemma lp_integral {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : Lp E 2 μ) :
    (∫ x, ‖v x‖^2 ∂μ) = ‖v‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [L2.inner_def] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h

lemma product_parseval {P : Pipe} (v : Lp Vel 2 (axialMeasure P)) :
    Integrable (fun q => ‖project q.2 (v q.1)‖^2) (frequencyMeasure P) ∧
    (∫ q, ‖project q.2 (v q.1)‖^2 ∂frequencyMeasure P) = ‖v‖^2 := by
  rw [frequency_prod]
  haveI : SFinite (axialMeasure P) := by cases P <;> unfold axialMeasure <;> infer_instance
  have hm : Measurable (fun q : ℝ × ℤ => ‖project q.2 (v q.1)‖^2) := by
    apply measurable_from_prod_countable_left
    intro n
    have h := (project n).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable v)
    exact h.norm.measurable.pow_const (2 : ℕ)
  have hi : Integrable (fun q => ‖project q.2 (v q.1)‖^2)
      ((axialMeasure P).prod Measure.count) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun a => count_integrable (v a), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), count_integral]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp only [count_integral, lp_integral]

lemma lift_ae {P : Pipe} {p : ℝ → ℤ → Prop}
    (h : ∀ᵐ a ∂axialMeasure P, ∀ n, p a n) :
    ∀ᵐ q ∂frequencyMeasure P, p q.1 q.2 := by
  rw [frequency_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq using hq q.2

end Pipeflow.FourierPipe
