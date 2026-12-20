/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Pipeflow.ModalGraphApply

/-! # Closed modal graphs and persistence of instability -/

namespace Pipeflow
open Filter Set MeasureTheory Graph Modal
open scoped ContDiff Topology

variable
    (hcount : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
      ∀ T : E →L[ℂ] E, IsCompactOperator T → (spectrum ℂ T).Countable)
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (hs : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ (f : Fin m → Scalar Ω) (g : Scalar Ω),
      (∃ d : Fin m → Scalar Ω, ∀ i, partialOn Ω False i g (d i)) → (∫ x in Ω, g x) = 0 →
      ∃! z, Graph.stokes Ω f g z)
    (hp : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ f : Scalar Ω, ∃! u, ∃ d, Graph.laplace Ω u d (-f))
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → cOne Ω →
      ∀ (f : Scalar Ω) (d : Fin m → Scalar Ω),
      (∀ i, partialOn Ω False i f (d i)) → (f, d) ∈ closure (smoothJets Ω))

include hcount rellich hs hp density

/-- Closed graphs and persistence for positive Reynolds numbers. At zero
angular and axial frequency we fix pressure by its integral.

The general inputs are compact spectrum countability from W. Rudin,
*Functional Analysis*, second edition, Theorem 4.25(c), compact embedding
and smooth approximation from H. Brezis, *Functional Analysis, Sobolev Spaces
and Partial Differential Equations*, Theorem 9.16 and Corollary 9.8,
and the Dirichlet results of Boyer and Fabrie IV.5.2 and IV.5.8 for Stokes
and Gilbarg and Trudinger 9.15 for Poisson. We use p = 2 and the zero extension convention
of Brezis, Proposition 9.18, for the homogeneous trace. -/
theorem modalGraphsAll :
    (∀ (a : ℝ) (n : ℤ), ∀ r R, 0 < r →
      IsClosed {q : ℝ × ℂ | q.1 ∈ Set.Icc r R ∧ Eigen q.1 a n q.2}) ∧
    (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ n,
      IsClosed {q : ℝ × ℂ | (n ≠ 0 ∨ δ ≤ |q.1|) ∧ Eigen R q.1 n q.2}) ∧
    (∀ r : ℝ, 0 < r → ∀ a n s, Eigen r a n s → 0 < s.re →
      ∀ᶠ t in 𝓝 r, ∃ z : ℂ, Eigen t a n z ∧ 0 < z.re) := by
  have hb := principal_bijective (solve_normalized hs hp)
  have hv (n : ℤ) (R : ℝ) (hR : 0 < R) (a : ℝ) := regular_value (green density) R hR a n
  have ho (n : ℤ) := ordinary n (hcount (domain n)) (low_compact rellich n) (hb n) (hv n)
  have hz := exceptional (hcount (domain 0)) (low_compact rellich 0) (hb 0) (hv 0)
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    by_cases h : n ≠ 0 ∨ a ≠ 0
    · exact (ho n).1 a h
    simp only [not_or, not_not] at h
    rcases h with ⟨rfl, rfl⟩
    exact hz.1 0 rfl
  · intro R hR δ hδ n
    refine (ho n).2.1 R hR {a : ℝ | n ≠ 0 ∨ δ ≤ |a|} ?_ ?_
    · by_cases h : n = 0
      · simp only [h, ne_eq, not_true_eq_false, false_or]
        exact isClosed_le continuous_const continuous_abs
      · simp [h]
    · intro a ha
      rcases ha with hn | ha
      · exact Or.inl hn
      · refine Or.inr (fun he => ?_)
        rw [he, abs_zero] at ha
        exact hδ.not_ge ha
  · intro r hr a n s
    by_cases h : n ≠ 0 ∨ a ≠ 0
    · exact (ho n).2.2 r hr a h s
    simp only [not_or, not_not] at h
    rcases h with ⟨rfl, rfl⟩
    exact hz.2.2 r hr 0 rfl s

/-- The nonzero-frequency formulation of `modalGraphsAll`.
It uses Rudin, *Functional Analysis* (2nd ed.), Theorem 4.25(c),
Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 9.16, Corollary 9.8 and Proposition 9.18, Boyer and Fabrie IV.5.2
and IV.5.8 for Stokes, and Gilbarg and Trudinger 9.15 for Poisson. -/
theorem modalGraphs :
    (∀ (a : ℝ) (n : ℤ), a ≠ 0 → ∀ r R, 0 < r →
      IsClosed {q : ℝ × ℂ | q.1 ∈ Set.Icc r R ∧ Eigen q.1 a n q.2}) ∧
    (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ n,
      IsClosed {q : ℝ × ℂ | (n ≠ 0 ∨ δ ≤ |q.1|) ∧ Eigen R q.1 n q.2}) ∧
    (∀ r : ℝ, 1 < r → ∀ a n s, a ≠ 0 → Eigen r a n s → 0 < s.re →
      ∀ᶠ t in 𝓝 r, ∃ z : ℂ, Eigen t a n z ∧ 0 < z.re) := by
  obtain ⟨hg, hc, hp'⟩ := modalGraphsAll hcount rellich hs hp density
  exact ⟨fun a n _ => hg a n, hc, fun r hr a n s _ => hp' r (lt_trans zero_lt_one hr) a n s⟩

end Pipeflow
