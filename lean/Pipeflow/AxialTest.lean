/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialBase

/-! # Testing scalar pipe derivatives with separated functions -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Set
open scoped ContDiff

private def xyPart : Point →L[ℝ] DiscPoint :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) i.castSucc

private def zPart : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) 2

private lemma xy_insert (x : DiscPoint) (t : ℝ) : xyPart ![x 0,x 1,t] = x := by
  funext i
  fin_cases i <;> rfl

private lemma xy_axis (t : ℝ) : xyPart (Pi.single 2 t) = 0 := by
  funext i
  change (Pi.single 2 t : Point) i.castSucc = 0
  fin_cases i <;> simp

private def separated (φ : DiscPoint → ℂ) (η : ℝ → ℂ) : Point → ℂ :=
  (η ∘ zPart) * (φ ∘ xyPart)

private lemma separated_test {P : Pipe} {φ : DiscPoint → ℂ} {η : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hη : timeTest P η) :
    Test P (separated φ η) := by
  refine ⟨(hη.1.comp zPart.contDiff).mul (hφ.comp xyPart.contDiff), ?_⟩
  cases P with
  | infinite =>
    have hk : IsCompact (tsupport η) := hη.2
    have hc : Continuous (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun q : ℝ × DiscPoint => q.2 0)
        fun_prop
      · change Continuous (fun q : ℝ × DiscPoint => q.2 1)
        fun_prop
      · exact continuous_fst
    apply HasCompactSupport.of_support_subset_isCompact ((hk.prod hs).image hc)
    intro x hx
    have hn : η (x 2) ≠ 0 ∧ φ (xyPart x) ≠ 0 := mul_ne_zero_iff.mp hx
    exact ⟨(x 2,xyPart x), ⟨subset_tsupport η hn.1, subset_tsupport φ hn.2⟩,
      by funext i; fin_cases i <;> rfl⟩
  | periodic L _ =>
    have hp : Function.Periodic η L := hη.2
    intro x
    change η ((x + Pi.single 2 L : Point) 2) * φ (xyPart (x + Pi.single 2 L)) =
      η (x 2) * φ (xyPart x)
    rw [Pi.add_apply, Pi.single_eq_same, hp, map_add, xy_axis, add_zero]

private lemma separated_support {φ : DiscPoint → ℂ} (η : ℝ → ℂ)
    (hs : tsupport φ ⊆ unitDisc) : tsupport (separated φ η) ⊆ pipe := by
  have h : tsupport (separated φ η) ⊆ tsupport (φ ∘ xyPart) :=
    tsupport_mul_subset_right (f := η ∘ zPart) (g := φ ∘ xyPart)
  exact fun _ hx => hs (tsupport_comp_subset_preimage φ xyPart.continuous (h hx))

private lemma separated_partial {φ : DiscPoint → ℂ} {η : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η) (i : Fin 3) (x : DiscPoint) (t : ℝ) :
    partialD i (separated φ η) ![x 0,x 1,t] =
      η t * fderiv ℝ φ x (xyPart (Pi.single i 1)) +
      φ x * fderiv ℝ η t ((Pi.single i 1 : Point) 2) := by
  let y : Point := ![x 0,x 1,t]
  have ha := ((hη.differentiable (by simp)) (zPart y)).hasFDerivAt.comp y zPart.hasFDerivAt
  have hb := ((hφ.differentiable (by simp)) (xyPart y)).hasFDerivAt.comp y xyPart.hasFDerivAt
  have he : partialD i (separated φ η) y =
      η t * fderiv ℝ φ (xyPart y) (xyPart (Pi.single i 1)) +
      φ (xyPart y) * fderiv ℝ η t ((Pi.single i 1 : Point) 2) :=
    congrArg (fun L : Point →L[ℝ] ℂ => L (Pi.single i 1)) (ha.mul hb).fderiv
  rwa [show xyPart y = x from xy_insert x t] at he

private lemma test_L2 {P : Pipe} {ψ : Point → ℂ} (h : Test P ψ) (i : Fin 3) :
    MemLp ψ 2 P.μ ∧ MemLp (partialD i ψ) 2 P.μ := by
  have hc : Continuous (partialD i ψ) :=
    (h.1.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  cases P with
  | infinite =>
    have hk : HasCompactSupport ψ := h.2
    exact ⟨(h.1.continuous.memLp_of_hasCompactSupport hk).restrict _,
      (hc.memLp_of_hasCompactSupport (hk.fderiv_apply ℝ (Pi.single i 1))).restrict _⟩
  | periodic L hL =>
    have hb : (Pipe.periodic L hL).cell ⊆ Icc ![-1,-1,0] ![1,1,L] := by
      intro x hx
      have h0 := abs_le.mp (Graph.coordBound (x := xyPart x) hx.1 0)
      have h1 := abs_le.mp (Graph.coordBound (x := xyPart x) hx.1 1)
      constructor
      · intro j
        fin_cases j
        · exact h0.1
        · exact h1.1
        · exact hx.2.1
      · intro j
        fin_cases j
        · exact h0.2
        · exact h1.2
        · exact hx.2.2.le
    have hl {F : Point → ℂ} (hF : Continuous F) : MemLp F 2 (Pipe.periodic L hL).μ := by
      apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
      exact (hF.norm.pow 2).integrableOn_Icc.mono_set hb
    exact ⟨hl h.1.continuous, hl hc⟩

private lemma test_integral
    {P : Pipe} (J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P))
    (hJ : ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0,x 1,t])
    (hm : MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ)
    (f : PipeScalar P) (η : ℝ → ℂ) (p : DiscScalar) {ψ : Point → ℂ}
    (hψ : MemLp ψ 2 P.μ)
    (he : ∀ᵐ x ∂discMeasure, ∀ t, ψ ![x 0,x 1,t] = η t * star (p x)) :
    (∫ t, η t * coeff p (J f) t ∂timeMeasure P) = ∫ y, ψ y * f y ∂P.μ := by
  letI : SFinite (timeMeasure P) := by cases P <;> simp only [timeMeasure] <;> infer_instance
  have hi : Integrable (fun y => ψ y * f y) P.μ := hψ.integrable_mul (Lp.memLp f)
  have hmap := integral_map (f := fun y => ψ y * f y) hm.measurable.aemeasurable
    (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at hmap
  have hj := hm.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hj
  rw [hmap, integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards [coeff_ae p (J f), hJ f] with t ht hslice
  rw [ht, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hslice, he] with x hx hx'
  change η t * (J f t x * star (p x)) = ψ ![x 0,x 1,t] * f ![x 0,x 1,t]
  rw [hx, hx' t, mul_assoc, mul_comm _ (star (p x))]

private lemma test_separated
    {P : Pipe} (J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P))
    (hJ : ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0,x 1,t])
    (hm : MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ)
    {φ : DiscPoint → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {η : ℝ → ℂ} (hη : timeTest P η)
    {p : DiscScalar} (hp : ∀ᵐ x ∂discMeasure, star (p x) = φ x)
    {f g : PipeScalar P} {w : Prop} {i : Fin 3} (hw : w ∨ tsupport φ ⊆ unitDisc)
    (h : ScalarD w i f g) (q : DiscScalar) (θ : ℝ → ℂ)
    (hd : ∀ᵐ x ∂discMeasure, ∀ t, partialD i (separated φ η) ![x 0,x 1,t] = θ t * star (q x)) :
    (∫ t, η t * coeff p (J g) t ∂timeMeasure P) = -∫ t, θ t * coeff q (J f) t ∂timeMeasure P := by
  have ht := separated_test hφ hs hη
  obtain ⟨ha,hb⟩ := test_L2 ht i
  have he : ∀ᵐ x ∂discMeasure, ∀ t, separated φ η ![x 0,x 1,t] = η t * star (p x) := by
    filter_upwards [hp] with x hx
    intro t
    change η t * φ (xyPart ![x 0,x 1,t]) = _
    rw [xy_insert, hx]
  rw [test_integral J hJ hm g η p ha he, test_integral J hJ hm f θ q hb hd]
  exact h _ ht (hw.imp_right (separated_support η))

theorem testX
    {P : Pipe} (J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P))
    (hJ : ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0,x 1,t])
    (hm : MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ)
    (φ : DiscPoint → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (η : ℝ → ℂ) (hη : timeTest P η)
    (p : DiscScalar) (hp : ∀ᵐ x ∂discMeasure, star (p x) = φ x)
    (f g : PipeScalar P)
    (w : Prop) (i : Fin 2) (hw : w ∨ tsupport φ ⊆ unitDisc)
    (q : DiscScalar) (hq : ∀ᵐ x ∂discMeasure, star (q x) = fderiv ℝ φ x (Pi.single i 1))
    (h : ScalarD w i.castSucc f g) :
    (∫ t, η t * coeff p (J g) t ∂timeMeasure P) = -∫ t, η t * coeff q (J f) t ∂timeMeasure P := by
  apply test_separated J hJ hm hφ hs hη hp hw h q η
  filter_upwards [hq] with x hx
  intro t
  have hxy : xyPart (Pi.single i.castSucc 1) = Pi.single i 1 := by
    funext j
    change (Pi.single i.castSucc 1 : Point) j.castSucc = _
    fin_cases i <;> fin_cases j <;> simp
  have hz : (Pi.single i.castSucc 1 : Point) 2 = 0 := by fin_cases i <;> simp
  rw [separated_partial hφ hη.1, hxy, hz, map_zero, mul_zero, add_zero, hx]

theorem testZ
    {P : Pipe} (J : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (timeMeasure P))
    (hJ : ∀ f, ∀ᵐ t ∂timeMeasure P, ∀ᵐ x ∂discMeasure, J f t x = f ![x 0,x 1,t])
    (hm : MeasurePreserving (fun q : ℝ × DiscPoint => (![q.2 0,q.2 1,q.1] : Point))
      ((timeMeasure P).prod discMeasure) P.μ)
    (φ : DiscPoint → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (η : ℝ → ℂ) (hη : timeTest P η)
    (p : DiscScalar) (hp : ∀ᵐ x ∂discMeasure, star (p x) = φ x)
    (f g : PipeScalar P)
    (hw : tsupport φ ⊆ unitDisc) (h : ScalarD False 2 f g) :
    (∫ t, η t * coeff p (J g) t ∂timeMeasure P) = -∫ t, deriv η t * coeff p (J f) t ∂timeMeasure P := by
  apply test_separated J hJ hm hφ hs hη hp (.inr hw) h p (deriv η)
  filter_upwards [hp] with x hx
  intro t
  rw [separated_partial hφ hη.1, xy_axis, map_zero, mul_zero, zero_add,
    Pi.single_eq_same, hx, mul_comm]
  rfl

end Pipeflow.FourierPipe
