/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphDomain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Compactness of the entries occurring below the principal order -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Set Metric
open scoped ContDiff

abbrev Field {d : ℕ} (Ω : Set (Fin d → ℝ)) := Lp ℂ 2 (volume.restrict Ω)

lemma discBounded : Bornology.IsBounded unitDisc :=
  isCompact_Icc.isBounded.subset
    (show unitDisc ⊆ Icc (fun _ => -1) (fun _ => 1) from
    fun _ hx => ⟨fun i => (abs_le.mp (coordBound hx i)).1,
      fun i => (abs_le.mp (coordBound hx i)).2⟩)

lemma discSmooth : ∃ F : DiscPoint → ℝ, ContDiff ℝ ∞ F ∧ unitDisc = {x | F x < 1} ∧
    ∀ x, F x = 1 → fderiv ℝ F x ≠ 0 := by
  refine ⟨fun x => x 0 ^ 2 + x 1 ^ 2, by fun_prop, rfl, ?_⟩
  intro x hx h
  have a (i : Fin 2) := ((ContinuousLinearMap.proj i : DiscPoint →L[ℝ] ℝ).hasFDerivAt
    (x := x)).pow 2
  have hh := congrArg (fun L : DiscPoint →L[ℝ] ℝ => L x) (((a 0).add (a 1)).fderiv.symm.trans h)
  norm_num [nsmul_eq_mul] at hh
  nlinarith

/-- Only the axial first derivatives enter the perturbation of divergence. -/
def low (n : ℤ) : domain n →L[ℂ] Data where
  toFun x := (vel x, prs x, fun i => du x i 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by unfold vel prs du; fun_prop

/-- Haïm Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Theorem 9.16 (Rellich–Kondrachov), compact injection
`W¹ᵖ(Ω) ↪ Lᵖ(Ω)` at p = 2. The hypothesis uses bounded C¹ domains given by
a regular defining function and the max norm on a function and its derivatives. -/
theorem low_compact
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Field Ω), IsCompact K ∧ ∀ (f : Field Ω) (g : Fin d → Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (n : ℤ) : IsCompactOperator (low n) := by
  obtain ⟨F, hF, he, hreg⟩ := discSmooth
  obtain ⟨K, hK, h⟩ := rellich 2 unitDisc discBounded ⟨F, hF.of_le (by simp), he, hreg⟩
  have entry (f : DiscScalar) (g : Fin 2 → DiscScalar)
      (hf : ‖f‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) (hd : ∀ i, DiscD False i f (g i)) : f ∈ K :=
    h f g hf hg fun i φ hφ hk hs => hd i φ hφ hk (Or.inr hs)
  refine (isCompactOperator_iff_image_closedBall_subset_compact (low n).toLinearMap zero_lt_one).mpr ?_
  refine ⟨(univ.pi (fun _ : Fin 3 => K)) ×ˢ (K ×ˢ univ.pi (fun _ : Fin 2 => K)),
    (isCompact_univ_pi fun _ => hK).prod (hK.prod (isCompact_univ_pi fun _ => hK)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hb : ‖(x : Jet)‖ ≤ 1 := by
    change ‖x‖ ≤ 1
    simpa [mem_closedBall] using hx
  have hu := (norm_fst_le (x : Jet)).trans hb
  have h₁ := (norm_snd_le (x : Jet)).trans hb
  have hp := (norm_fst_le (x : Jet).2).trans h₁
  have h₂ := (norm_snd_le (x : Jet).2).trans h₁
  have hd := (norm_fst_le (x : Jet).2.2).trans h₂
  have h₃ := (norm_snd_le (x : Jet).2.2).trans h₂
  have hdd := (norm_fst_le (x : Jet).2.2.2).trans h₃
  have hdp := (norm_snd_le (x : Jet).2.2.2).trans h₃
  have db (i : Fin 2) (j : Fin 3) : ‖du x i j‖ ≤ 1 :=
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans hd)
  refine ⟨fun j _ => entry (vel x j) (fun i => du x i j)
    ((norm_le_pi_norm _ j).trans hu) (fun i => db i j)
      (fun i => weak_interior (x.property.2.1 i j)), ?_, ?_⟩
  · exact entry (prs x) (dp x) hp (fun i => (norm_le_pi_norm _ i).trans hdp) x.property.2.2.2
  · intro i _
    exact entry (du x i 2) (fun k => ddu x i k 2) (db i 2)
      (fun k => (norm_le_pi_norm _ 2).trans ((norm_le_pi_norm _ k).trans
        ((norm_le_pi_norm _ i).trans hdd))) (fun k => x.property.2.2.1 i k 2)

end Pipeflow.Graph

