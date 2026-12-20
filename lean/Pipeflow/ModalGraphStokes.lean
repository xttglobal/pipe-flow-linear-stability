/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphMean

/-! # The two Dirichlet problems on a bounded domain -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Set Modal

variable {m : ℕ}

/-- The field has trace zero, first derivatives d, and Laplacian l in L².
We express the trace condition by the zero extension as in H. Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Proposition 9.18 (i) ⇔ (iii). -/
def laplace (Ω : Set (Fin m → ℝ)) (u : Scalar Ω) (d : Fin m → Scalar Ω) (l : Scalar Ω) : Prop :=
  (∀ i, partialOn Ω True i u (d i)) ∧
  ∃ dd : Fin m → Fin m → Scalar Ω,
    (∀ i k, partialOn Ω False k (d i) (dd i k)) ∧ ∑ i, dd i i = l

/-- Strong solution with zero trace of Δu − ∇p = f, div u = g, ∫ p = 0. -/
def stokes (Ω : Set (Fin m → ℝ)) (f : Fin m → Scalar Ω) (g : Scalar Ω)
    (z : (Fin m → Scalar Ω) × Scalar Ω) : Prop :=
  (∫ x in Ω, z.2 x) = 0 ∧
  ∃ (d : Fin m → Fin m → Scalar Ω) (p : Fin m → Scalar Ω),
    (∀ i, partialOn Ω False i z.2 (p i)) ∧
    (∀ j, laplace Ω (z.1 j) (d j) (p j + f j)) ∧ ∑ j, d j j = g

def component (u : DiscScalar) (d : Grad) (l : DiscScalar) : Prop :=
  (∀ i, DiscD True i u (d i)) ∧
  ∃ dd : Fin 2 → Grad, (∀ i k, DiscD False k (d i) (dd i k)) ∧ dd 0 0 + dd 1 1 = l

lemma laplace_iff (u : DiscScalar) (d : Grad) (l : DiscScalar) :
    laplace unitDisc u d l ↔ component u d l := by
  simp only [laplace, Fin.sum_univ_two]
  rfl

def normalized (f : DiscVector) (g : DiscScalar) (z : DiscVector × DiscScalar) : Prop :=
  total z.2 = 0 ∧ ∃ (d : Fin 3 → Grad) (p : Grad),
    (∀ i, DiscD False i z.2 (p i)) ∧
    (∀ j, component (z.1 j) (d j) (planar p j - f j)) ∧ d 0 0 + d 1 1 = g

def trunc (u : DiscVector) : Grad := ![u 0, u 1]

lemma split_problem (f : DiscVector) (g : DiscScalar) (z : DiscVector × DiscScalar) :
    normalized f g z ↔ stokes unitDisc (-trunc f) g (trunc z.1, z.2) ∧
      ∃ d, laplace unitDisc (z.1 2) d (-f 2) := by
  constructor
  · rintro ⟨ht,d,p,hp,hc,hd⟩
    refine ⟨⟨(total_eq z.2).symm.trans ht, ![d 0, d 1], p, hp, ?_, ?_⟩, d 2, ?_⟩
    · intro j
      rw [laplace_iff]
      fin_cases j
      · change component (z.1 0) (d 0) (p 0 + -f 0)
        rw [← sub_eq_add_neg]
        exact hc 0
      · change component (z.1 1) (d 1) (p 1 + -f 1)
        rw [← sub_eq_add_neg]
        exact hc 1
    · rw [Fin.sum_univ_two]
      exact hd
    · rw [laplace_iff, ← zero_sub (f 2)]
      exact hc 2
  · rintro ⟨⟨ht,d,p,hp,hc,hd⟩,w,hw⟩
    rw [Fin.sum_univ_two] at hd
    refine ⟨(total_eq z.2).trans ht, ![d 0,d 1,w], p, hp, ?_, hd⟩
    intro j
    fin_cases j
    · rw [sub_eq_add_neg]
      exact (laplace_iff _ _ _).mp (hc 0)
    · rw [sub_eq_add_neg]
      exact (laplace_iff _ _ _).mp (hc 1)
    · change component (z.1 2) w (0 - f 2)
      rw [zero_sub]
      exact (laplace_iff _ _ _).mp hw

/-- Boyer and Fabrie IV.5.2 and IV.5.8 for the Stokes system and
Gilbarg and Trudinger 9.15 for the Poisson equation.
We use the existence and uniqueness assertions at constant exponent 2 with
zero boundary values. The sign convention for the Poisson equation is −Δu = f. -/
theorem solve_normalized
    (hs : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ (f : Fin m → Scalar Ω) (g : Scalar Ω),
      (∃ d : Fin m → Scalar Ω, ∀ i, partialOn Ω False i g (d i)) → (∫ x in Ω, g x) = 0 →
      ∃! z, stokes Ω f g z)
    (hp : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ f : Scalar Ω, ∃! u, ∃ d, laplace Ω u d (-f))
    (f : DiscVector) (g : DiscScalar) (hg : ∃ d : Grad, ∀ i, DiscD False i g (d i))
    (ht : total g = 0) : ∃! z, normalized f g z := by
  obtain ⟨⟨u,p⟩, hu, uu⟩ := hs 2 le_rfl unitDisc Graph.discOpen discConnected
    Modal.discBounded discRegular (-trunc f) g hg ((total_eq g).symm.trans ht)
  obtain ⟨w,hw,uw⟩ := hp 2 le_rfl unitDisc Graph.discOpen discConnected
    Modal.discBounded discRegular (f 2)
  refine ⟨(![u 0,u 1,w],p), (split_problem _ _ _).mpr ⟨?_,hw⟩, ?_⟩
  · have h : trunc ![u 0,u 1,w] = u := by funext i; fin_cases i <;> rfl
    change stokes unitDisc (-trunc f) g (trunc ![u 0,u 1,w], p)
    rwa [h]
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := (split_problem _ _ _).mp hz
    have he := uu _ hz₁
    have h' : trunc z.1 = u := congrArg Prod.fst he
    have he' := congrArg Prod.snd he
    refine Prod.ext ?_ he'
    funext j
    fin_cases j
    · exact congrFun h' 0
    · exact congrFun h' 1
    · exact uw _ hz₂

end Pipeflow.Graph

