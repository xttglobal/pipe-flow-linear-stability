/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialBase
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Slicing a pipe function along the axial coordinate -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory TopologicalSpace Set

/-- Inserting the axial coordinate last carries the product measure to the pipe cell. -/
theorem combine_mp (P : Pipe) :
    MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0, q.2 1, q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ := by
  let e : Point ≃ᵐ ℝ × DiscPoint :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 + 1) => ℝ) 2
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (2 + 1) => ℝ) 2
  have eq : (⇑e.symm) = fun q : ℝ × DiscPoint => (![q.2 0, q.2 1, q.1] : Point) := by
    funext q
    apply e.injective
    rw [e.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have h := he.symm.restrict_preimage_emb e.symm.measurableEmbedding P.cell
  rw [eq] at h
  suffices hd : (timeMeasure P).prod discMeasure =
      (volume.prod volume).restrict
        ((fun q : ℝ × DiscPoint => (![q.2 0, q.2 1, q.1] : Point)) ⁻¹' P.cell) by
    rw [hd]
    exact h
  cases P with
  | infinite =>
    have hr : (volume : Measure ℝ) = volume.restrict univ := Measure.restrict_univ.symm
    unfold timeMeasure discMeasure
    rw [hr, Measure.prod_restrict, Measure.restrict_univ]
    apply congrArg (volume.prod volume).restrict
    ext q
    exact and_iff_right (mem_univ q.1)
  | periodic L hL =>
    unfold timeMeasure discMeasure
    rw [Measure.prod_restrict]
    apply congrArg (volume.prod volume).restrict
    ext q
    exact and_comm

private lemma norm_sq_Lp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp_rw [inner_self_eq_norm_sq]

/-- Test measurability on the open balls in the separable disc space. -/
private lemma measurable_by_dist {μ : Measure ℝ} {g : ℝ → DiscScalar}
    (h : ∀ p : DiscScalar, AEMeasurable (fun t => dist (g t) p) μ) :
    AEStronglyMeasurable g μ := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let B := {s : Set DiscScalar | ∃ p r, s = Metric.ball p r}
  have hB : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨p, r, rfl⟩
      exact Metric.isOpen_ball
    · intro p u hp hu
      obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp hu p hp
      exact ⟨Metric.ball p r, ⟨p, r, rfl⟩, Metric.mem_ball_self hr, hru⟩
  borelize (DiscScalar : Type)
  apply AEMeasurable.aestronglyMeasurable
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace ℝ μ) DiscScalar _ (borel DiscScalar) g
  rw [hB.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro s ⟨p, r, rfl⟩
  exact (h p).nullMeasurable measurableSet_Iio

variable {μ : Measure ℝ}

private lemma sections_measurable (f : Lp ℂ 2 (μ.prod discMeasure)) (g : ℝ → DiscScalar)
    (hg : ∀ᵐ t ∂μ, ∀ᵐ x ∂discMeasure, g t x = f (t, x)) :
    AEStronglyMeasurable g μ := by
  apply measurable_by_dist
  intro p
  have hm : StronglyMeasurable (fun q : ℝ × DiscPoint => ‖f q - p q.2‖ ^ 2) :=
    ((Lp.stronglyMeasurable f).sub ((Lp.stronglyMeasurable p).comp_measurable
      measurable_snd)).norm.pow 2
  refine hm.integral_prod_right' (ν := discMeasure) |>.measurable.sqrt.aemeasurable.congr ?_
  filter_upwards [hg] with t ht
  have he : (∫ x, ‖f (t, x) - p x‖ ^ 2 ∂discMeasure) = ‖g t - p‖ ^ 2 := by
    rw [norm_sq_Lp]
    apply integral_congr_ae
    filter_upwards [ht, Lp.coeFn_sub (g t) p] with x hx hsub
    rw [hsub, Pi.sub_apply, hx]
  rw [he, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

variable [SFinite μ]

private lemma section_exists (f : Lp ℂ 2 (μ.prod discMeasure)) :
    ∃ F : Lp DiscScalar 2 μ, ‖F‖ = ‖f‖ ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂discMeasure, F t x = f (t, x) := by
  classical
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  let g (t : ℝ) : DiscScalar :=
    if h : MemLp (fun x => f (t, x)) 2 discMeasure then h.toLp _ else 0
  have hg : ∀ᵐ t ∂μ, ∀ᵐ x ∂discMeasure, g t x = f (t, x) := by
    filter_upwards [hi.prod_right_ae, (Lp.aestronglyMeasurable f).prodMk_left] with t ht hm
    have h := (memLp_two_iff_integrable_sq_norm hm).mpr ht
    rw [show g t = h.toLp _ from dif_pos h]
    exact h.coeFn_toLp
  have hn : (fun t => ‖g t‖ ^ 2) =ᵐ[μ] fun t => ∫ x, ‖f (t, x)‖ ^ 2 ∂discMeasure := by
    filter_upwards [hg] with t ht
    rw [norm_sq_Lp]
    exact integral_congr_ae (ht.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hmem : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm
    (sections_measurable f g hg)).mpr (hi.integral_prod_left.congr hn.symm)
  refine ⟨hmem.toLp g, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_Lp, norm_sq_Lp f, integral_prod _ hi, ← integral_congr_ae hn]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht]
  · filter_upwards [hmem.coeFn_toLp, hg] with t ht h
    rw [ht]
    exact h

private lemma section_isometry (μ : Measure ℝ) [SFinite μ] :
    ∃ S : Lp ℂ 2 (μ.prod discMeasure) →ₗᵢ[ℂ] Lp DiscScalar 2 μ,
      ∀ f, ∀ᵐ t ∂μ, ∀ᵐ x ∂discMeasure, S f t x = f (t, x) := by
  choose S hn hs using section_exists (μ := μ)
  refine ⟨{ toFun := S, map_add' := ?_, map_smul' := ?_, norm_map' := hn }, hs⟩
  · intro f g
    apply Lp.ext
    filter_upwards [hs (f + g), hs f, hs g, Lp.coeFn_add (S f) (S g),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)] with t h h₁ h₂ ha hb
    rw [ha, Pi.add_apply]
    apply Lp.ext
    filter_upwards [h, h₁, h₂, Lp.coeFn_add (S f t) (S g t), hb] with x hx hf hg h' h''
    rw [hx, h'', h', Pi.add_apply, Pi.add_apply, hf, hg]
  · intro c f
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [hs (c • f), hs f, Lp.coeFn_smul c (S f),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with t h h₁ ha hb
    rw [ha, Pi.smul_apply]
    apply Lp.ext
    filter_upwards [h, h₁, Lp.coeFn_smul c (S f t), hb] with x hx hf h' h''
    rw [hx, h'', h', Pi.smul_apply, Pi.smul_apply, hf]

/-- The axial slicing map preserves the scalar pipe norm and represents the actual slices. -/
theorem axialFubini (P : Pipe) :
    ∃ J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P),
      ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0, x 1, t] := by
  letI : SFinite (timeMeasure P) := by cases P <;> unfold timeMeasure <;> infer_instance
  obtain ⟨S, hs⟩ := section_isometry (timeMeasure P)
  let T : PipeScalar P →ₗᵢ[ℂ] Lp ℂ 2 ((timeMeasure P).prod discMeasure) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (combine_mp P)
  refine ⟨S.comp T, fun f => ?_⟩
  filter_upwards [hs (T f), Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving f (combine_mp P))]
    with t ht he
  filter_upwards [ht, he] with x hx h using hx.trans h

end Pipeflow.FourierPipe
