/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinFourier
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Axial translations of square-integrable fields -/

noncomputable section
namespace Pipeflow.Stokes
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff ComplexConjugate

abbrev Line := Velocity .infinite
abbrev axis : Point := Pi.single 2 1

def shift (t : ℝ) : C(Point,Point) := ⟨fun x => x + t • axis,by fun_prop⟩

theorem shift_mem (t : ℝ) (x : Point) : shift t x ∈ pipe ↔ x ∈ pipe := by
  simp [pipe, shift, axis]

theorem shift_emb (t : ℝ) : MeasurableEmbedding (shift t) :=
  (Homeomorph.addRight (t • axis)).measurableEmbedding

theorem shift_mp (t : ℝ) : MeasurePreserving (shift t) Pipe.infinite.μ Pipe.infinite.μ := by
  have h : MeasurePreserving (shift t) volume volume :=
    measurePreserving_add_right volume (t • axis)
  have e : shift t ⁻¹' pipe = pipe := Set.ext (shift_mem t)
  have a := h.restrict_preimage_emb (shift_emb t) pipe
  rw [e] at a
  exact a

def moved (g : Line) (t : ℝ) : Line :=
  Lp.compMeasurePreserving (shift (-t)) (shift_mp (-t)) g

lemma moved_ae (g : Line) (t : ℝ) :
    ∀ᵐ x ∂Pipe.infinite.μ, moved g t x = g (shift (-t) x) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma moved_zero (g : Line) : moved g 0 = g := by
  apply Lp.ext
  filter_upwards [moved_ae g 0] with x hx
  simpa [shift] using hx

lemma moved_continuous (g : Line) : Continuous (moved g) := by
  letI : IsLocallyFiniteMeasure Pipe.infinite.μ :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume.restrict pipe))
  letI : Pipe.infinite.μ.InnerRegularCompactLTTop :=
    inferInstanceAs ((volume.restrict pipe).InnerRegularCompactLTTop)
  have hc : Continuous (fun t : ℝ => shift (-t)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × Point => p.2 + (-p.1) • axis
    fun_prop
  exact (continuous_const (y := g)).compMeasurePreservingLp hc (fun t => shift_mp (-t))
    (by norm_num)

/-- A bounded, strictly increasing weight detects any nonzero field
invariant under a unit axial translation, even with infinite volume. -/
lemma invariant_zero (g : Line) (h : moved g 1 = g) : g = 0 := by
  let w (x : Point) := Real.arctan (x 2) * ‖g x‖^2
  have hw : Integrable w Pipe.infinite.μ := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    refine hi.bdd_mul (c := Real.pi / 2)
      (Real.continuous_arctan.comp (continuous_apply 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have he := moved_ae g 1
  rw [h] at he
  have hl (x : Point) : Real.arctan (shift (-1) x 2) < Real.arctan (x 2) := by
    apply Real.arctan_strictMono
    simp [shift,axis]
  have hm : w ∘ shift (-1) ≤ᵐ[Pipe.infinite.μ] w := by
    filter_upwards [he] with x hx
    simp only [Function.comp_apply,w,← hx]
    exact mul_le_mul_of_nonneg_right (hl x).le (sq_nonneg _)
  have ha := (integral_eq_iff_of_ae_le ((shift_mp (-1)).integrable_comp_of_integrable hw) hw hm).mp
    ((shift_mp (-1)).integral_comp (shift_emb (-1)) w)
  apply Lp.ext
  filter_upwards [ha,he,Lp.coeFn_zero Vector3 2 Pipe.infinite.μ] with x hx h1 h0
  rw [h0]
  change g x = 0
  simp only [Function.comp_apply,w,← h1] at hx
  by_contra hn
  exact (mul_lt_mul_of_pos_right (hl x) (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne hx

lemma gradient_difference (g : Line) (hg : Solenoidal g) (hd : Gradient (g - moved g 1)) :
    g = 0 := by
  have ho := hg _ hd
  rw [inner_sub_left, sub_eq_zero] at ho
  have hn : ‖moved g 1‖ = ‖g‖ := Lp.norm_compMeasurePreserving _ _
  apply invariant_zero
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq (𝕜 := ℂ),
    ← ho, inner_self_eq_norm_sq, hn]
  ring

lemma diff_test {φ : Point → ℂ} (hφ : Test .infinite φ) (i : Fin 3) :
    Test .infinite (partialD i φ) :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    (show HasCompactSupport φ from hφ.2).fderiv_apply ℝ _⟩

lemma pairing {φ : Point → ℂ} (hφ : Test .infinite φ) (i : Fin 3) :
    ∃ T : Line →L[ℂ] ℂ, ∀ g, T g = ∫ x, φ x * g x i ∂Pipe.infinite.μ := by
  let b (x) := EuclideanSpace.single i (conj (φ x))
  have hc : Continuous b := by
    have h := hφ.1.continuous
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Pi.single_apply] using h.star
    · simp [hj]; exact continuous_const
  have hs : HasCompactSupport b :=
    (show HasCompactSupport φ from hφ.2).comp_left (g := fun z => EuclideanSpace.single i (conj z))
      (by simp)
  have hm : MemLp b 2 Pipe.infinite.μ := by
    change MemLp b 2 (volume.restrict pipe)
    exact hc.memLp_of_hasCompactSupport hs
  refine ⟨innerSL ℂ (hm.toLp b),fun g => ?_⟩
  rw [innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx, show b x = _ from rfl, EuclideanSpace.inner_single_left, starRingEnd_self_apply]

lemma pairing_moved (φ : Point → ℂ) (i : Fin 3) (g : Line) (t : ℝ) :
    (∫ x, φ x * moved g t x i ∂Pipe.infinite.μ) =
    ∫ x, φ (shift t x) * g x i ∂Pipe.infinite.μ := by
  rw [← (shift_mp (-t)).integral_comp (shift_emb (-t)) (fun x => φ (shift t x) * g x i)]
  apply integral_congr_ae
  filter_upwards [moved_ae g t] with x hx
  rw [hx]
  simp [shift,neg_smul]

end Pipeflow.Stokes
