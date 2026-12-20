/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeProduct

/-! Applying the same scalar partial transform in the three Cartesian components. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal

abbrev PipeScalar (P : Pipe) := Lp ℂ 2 P.μ

variable {P : Pipe}

def comp (j : Fin 3) : Velocity P →L[ℂ] PipeScalar P :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℂ) j).compLpL 2 P.μ

lemma comp_ae (j : Fin 3) (u : Velocity P) : ∀ᵐ x ∂P.μ, comp j u x = u x j := by
  unfold comp
  filter_upwards [(PiLp.proj 2 (fun _ : Fin 3 => ℂ) j : Vector3 →L[ℂ] ℂ).coeFn_compLpL u] with x hx
  rw [hx]
  rfl

def incl (i : Fin 3) : DiscScalar →L[ℂ] Vel :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => DiscScalar)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℂ _ else 0)

lemma incl_apply (i j : Fin 3) (v : DiscScalar) : incl i v j = if j = i then v else 0 := by
  change (if j = i then ContinuousLinearMap.id ℂ DiscScalar else 0) v = _
  split <;> rfl

variable (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))

def liftLinear : Velocity P →ₗ[ℂ] Lp Vel 2 (axialMeasure P) :=
  ∑ i : Fin 3, ((incl i).compLpL 2 (axialMeasure P)).toLinearMap.comp
    (S.toLinearMap.comp (comp i).toLinearMap)

lemma lift_ae_comp (u : Velocity P) :
    ∀ᵐ a ∂axialMeasure P, ∀ j, liftLinear S u a j = S (comp j u) a := by
  have h : liftLinear S u = ∑ i, (incl i).compLp (S (comp i u)) := by
    rw [liftLinear, LinearMap.sum_apply]
    rfl
  rw [h]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => (incl i).compLp (S (comp i u))),
    ae_all_iff.mpr (fun i => (incl i).coeFn_compLp (S (comp i u)))] with a ha hb
  intro j
  rw [ha]
  have hs (v : Vel) : v j = atComp j v := rfl
  rw [hs, map_sum]
  simp only [hb, show ∀ x : Vel, atComp j x = x j from fun x => rfl, incl_apply]
  simp

lemma sum_norm {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : Lp (PiLp 2 (fun _ : Fin 3 => E)) 2 μ)
    (w : Fin 3 → Lp E 2 μ) (h : ∀ᵐ x ∂μ, ∀ j, v x j = w j x) :
    ‖v‖^2 = ∑ j, ‖w j‖^2 := by
  simp_rw [← lp_integral]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    simp only [PiLp.norm_sq_eq_of_L2, hx]
  · exact fun i _ => (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (w i))).mp (Lp.memLp (w i))

def axial : Velocity P →ₗᵢ[ℂ] Lp Vel 2 (axialMeasure P) where
  toLinearMap := liftLinear S
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      sum_norm _ _ (lift_ae_comp S u), sum_norm u (fun i => comp i u)
        (ae_all_iff.mpr fun i => (comp_ae i u).mono fun _ h => h.symm)]
    simp only [LinearIsometry.norm_map]

lemma axial_comp (u : Velocity P) :
    ∀ᵐ a ∂axialMeasure P, ∀ j, axial S u a j = S (comp j u) a := lift_ae_comp S u

end Pipeflow.FourierPipe
