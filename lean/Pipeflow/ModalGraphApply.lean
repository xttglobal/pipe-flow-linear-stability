/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphPencil
import Pipeflow.ModalGraphZero
import Pipeflow.ModalGraphEnergy

/-! # Applying the compact pencil argument to the modal equations -/

namespace Pipeflow.Graph
open Filter Set
open scoped Topology

lemma ordinary (n : ℤ)
    (hc : ∀ T : domain n →L[ℂ] domain n, IsCompactOperator T → (spectrum ℂ T).Countable)
    (hl : IsCompactOperator (low n))
    (hb : ∀ y : target n, ∃! x : domain n, principal n x = y)
    (hv : ∀ R : ℝ, 0 < R → ∀ a, ∃ w, ¬ Eigen R a n w) :
    (∀ a ∈ {a : ℝ | n ≠ 0 ∨ a ≠ 0}, ∀ r R, 0 < r →
      IsClosed {q : ℝ × ℂ | q.1 ∈ Icc r R ∧ Eigen q.1 a n q.2}) ∧
    (∀ R : ℝ, 0 < R → ∀ A : Set ℝ, IsClosed A → A ⊆ {a : ℝ | n ≠ 0 ∨ a ≠ 0} →
      IsClosed {q : ℝ × ℂ | q.1 ∈ A ∧ Eigen R q.1 n q.2}) ∧
    (∀ r : ℝ, 0 < r → ∀ a ∈ {a : ℝ | n ≠ 0 ∨ a ≠ 0}, ∀ s, Eigen r a n s → 0 < s.re →
      ∀ᶠ t in 𝓝 r, ∃ z : ℂ, Eigen t a n z ∧ 0 < z.re) := by
  obtain ⟨S,hS⟩ := inverse_on (principal n) (target n) hb
  exact modalPencilGraphs hc n {a : ℝ | n ≠ 0 ∨ a ≠ 0}
    (fun R a => lift S (constantTerm n R a) (constant_mem R a))
    (fun R _ => lift S (linearTerm R) (linear_mem R))
    (lift_cont S (fun p => constantTerm n p.1 p.2) (fun p => constant_mem p.1 p.2) (constant_cont n))
    (lift_cont S (fun p => linearTerm p.1) (fun p => linear_mem p.1) linear_cont)
    (fun R a => lift_compact S (constantTerm n R a) (constant_mem R a) hl)
    (fun R _ => lift_compact S (linearTerm R) (linear_mem R) hl)
    (fixed_iff S hS) (fun R hR a _ => hv R hR a)

lemma exceptional
    (hc : ∀ T : domain 0 →L[ℂ] domain 0, IsCompactOperator T → (spectrum ℂ T).Countable)
    (hl : IsCompactOperator (low 0))
    (hb : ∀ y : target 0, ∃! x : domain 0, principal 0 x = y)
    (hv : ∀ R : ℝ, 0 < R → ∀ a, ∃ w, ¬ Eigen R a 0 w) :
    (∀ a ∈ ({0} : Set ℝ), ∀ r R, 0 < r →
      IsClosed {q : ℝ × ℂ | q.1 ∈ Icc r R ∧ Eigen q.1 a 0 q.2}) ∧
    (∀ R : ℝ, 0 < R → ∀ A : Set ℝ, IsClosed A → A ⊆ ({0} : Set ℝ) →
      IsClosed {q : ℝ × ℂ | q.1 ∈ A ∧ Eigen R q.1 0 q.2}) ∧
    (∀ r : ℝ, 0 < r → ∀ a ∈ ({0} : Set ℝ), ∀ s, Eigen r a 0 s → 0 < s.re →
      ∀ᶠ t in 𝓝 r, ∃ z : ℂ, Eigen t a 0 z ∧ 0 < z.re) := by
  obtain ⟨S,hS⟩ := inverse_on (principal 0) (target 0) hb
  exact modalPencilGraphs hc 0 ({0} : Set ℝ)
    (fun R a => lift S (body R a) (body_mem R a))
    (fun R _ => lift S (linearTerm R) (linear_mem R))
    (lift_cont S (fun p => body p.1 p.2) (fun p => body_mem p.1 p.2) body_cont)
    (lift_cont S (fun p => linearTerm p.1) (fun p => linear_mem p.1) linear_cont)
    (fun R a => lift_compact S (body R a) (body_mem R a) hl)
    (fun R _ => lift_compact S (linearTerm R) (linear_mem R) hl)
    (fun R hR a ha => by
      have e : a = 0 := ha
      subst a
      exact zero_fixed_iff S hS R hR)
    (fun R hR a _ => hv R hR a)

end Pipeflow.Graph
