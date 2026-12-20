/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipePressure
import Pipeflow.FourierPipeProduct
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A solenoidal projection gives a limit of gradients. Take the limit after transforming. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal Filter
open scoped Topology

def sections (μ : Measure ℝ) : Submodule ℂ (Lp Vel 2 μ) where
  carrier := {v | ∀ᵐ a ∂μ, v a ∈ gradients a}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero Vel 2 μ] with a ha
    rw [ha]
    exact (gradients a).zero_mem
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy, Lp.coeFn_add x y] with a h k e
    rw [e]
    exact (gradients a).add_mem h k
  smul_mem' := by
    intro c x hx
    filter_upwards [hx, Lp.coeFn_smul c x] with a h e
    rw [e]
    exact (gradients a).smul_mem _ h

lemma sections_closed {μ : Measure ℝ} (hc : ∀ a, IsClosed (gradients a : Set Vel)) :
    IsClosed (sections μ : Set (Lp Vel 2 μ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f g hf hg
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hh : ∀ᵐ a ∂μ, ∀ n, f (s n) a ∈ gradients a := ae_all_iff.mpr fun n => hf _
  change ∀ᵐ a ∂μ, g a ∈ gradients a
  filter_upwards [hs,hh] with a ha hb
  exact (hc a).mem_of_tendsto ha (Eventually.of_forall hb)

lemma projected_gradient {P : Pipe} (T : Velocity P →ₗᵢ[ℂ] Lp Vel 2 (axialMeasure P))
    (hc : ∀ a, IsClosed (gradients a : Set Vel))
    (ht : ∀ g, Gradient g → ∀ᵐ a ∂axialMeasure P, T g a ∈ gradients a)
    (v : Velocity P) :
    ∀ᵐ a ∂axialMeasure P, T (v - (helmholtz P v).val) a ∈ gradients a := by
  let K := (sections (axialMeasure P)).comap T.toLinearMap
  have hk : IsClosed (K : Set (Velocity P)) := (sections_closed hc).preimage T.continuous
  have hle : Kᗮ ≤ solenoidalSpace P := by
    intro u hu g hg
    exact (K.mem_orthogonal u).mp hu g (ht g hg)
  letI := solenoidalComplete P
  letI := hk.completeSpace_coe
  have h := Submodule.orthogonal_le hle
    (Submodule.sub_starProjection_mem_orthogonal (K := solenoidalSpace P) v)
  rw [K.orthogonal_orthogonal] at h
  exact h

end Pipeflow.FourierPipe
