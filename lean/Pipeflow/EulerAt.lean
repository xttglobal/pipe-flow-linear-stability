/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.WaveBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Local calculus for θ = r d/dr -/
noncomputable section
namespace Pipeflow
open scoped ComplexConjugate ContDiff

def EulerAt (f : ℝ → ℂ) (v : ℂ) (r : ℝ) : Prop :=
  ∃ d : ℂ, HasDerivAt f d r ∧ (r:ℂ)*d = v

namespace EulerAt
variable {f g : ℝ → ℂ} {u v : ℂ} {r : ℝ}

lemma smooth (h : ContDiff ℝ ∞ f) (r : ℝ) : EulerAt f (euler f r) r :=
  ⟨_, ((contDiff_infty_iff_deriv.mp h).1 r).hasDerivAt, rfl⟩

lemma const (z : ℂ) (r : ℝ) : EulerAt (fun _ => z) 0 r :=
  ⟨_, hasDerivAt_const r z, mul_zero _⟩

lemma congr (h : EulerAt f u r) (e : u = v) : EulerAt f v r := e ▸ h

lemma add (hf : EulerAt f u r) (hg : EulerAt g v r) :
    EulerAt (fun t => f t + g t) (u+v) r := by
  obtain ⟨d, h, rfl⟩ := hf
  obtain ⟨e, k, rfl⟩ := hg
  exact ⟨_, h.fun_add k, mul_add _ _ _⟩

lemma sub (hf : EulerAt f u r) (hg : EulerAt g v r) :
    EulerAt (fun t => f t - g t) (u-v) r := by
  obtain ⟨d, h, rfl⟩ := hf
  obtain ⟨e, k, rfl⟩ := hg
  exact ⟨_, h.fun_sub k, mul_sub _ _ _⟩

lemma mul (hf : EulerAt f u r) (hg : EulerAt g v r) :
    EulerAt (fun t => f t * g t) (u*g r + f r*v) r := by
  obtain ⟨d, h, rfl⟩ := hf
  obtain ⟨e, k, rfl⟩ := hg
  exact ⟨_, h.fun_mul k, by ring⟩

lemma cmul (a : ℂ) (hf : EulerAt f u r) : EulerAt (fun t => a*f t) (a*u) r :=
  ((const a r).mul hf).congr (by rw [zero_mul, zero_add])

lemma div (hf : EulerAt f u r) (hg : EulerAt g v r) (hne : g r ≠ 0) :
    EulerAt (fun t => f t / g t) ((u*g r - f r*v) / (g r)^2) r := by
  obtain ⟨d, h, rfl⟩ := hf
  obtain ⟨e, k, rfl⟩ := hg
  exact ⟨_, h.fun_div k hne, by ring⟩

lemma bar (hf : EulerAt f u r) : EulerAt (fun t => conj (f t)) (conj u) r := by
  obtain ⟨d, h, rfl⟩ := hf
  exact ⟨_, Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r h,
    by rw [map_mul, Complex.conj_ofReal]; try rfl⟩

lemma real (hf : EulerAt f u r) :
    ∃ d, HasDerivAt (fun t => (f t).re) d r ∧ r*d = u.re := by
  obtain ⟨d, h, rfl⟩ := hf
  exact ⟨_, Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h,
    (Complex.re_ofReal_mul r d).symm⟩

lemma imag (hf : EulerAt f u r) :
    ∃ d, HasDerivAt (fun t => (f t).im) d r ∧ r*d = u.im := by
  obtain ⟨d, h, rfl⟩ := hf
  exact ⟨_, Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h,
    (Complex.im_ofReal_mul r d).symm⟩

lemma radius (r : ℝ) : EulerAt (fun t => (t:ℂ)^2) (2*(r:ℂ)^2) r := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 r := by simpa using (hasDerivAt_id' r).ofReal_comp
  simp only [sq]
  exact ⟨_, h.fun_mul h, by ring⟩

lemma N (n : ℕ) (l r : ℝ) : EulerAt (fun t : ℝ => waveN n l ((t:ℂ)^2))
    (2*(l:ℂ)^2*(r:ℂ)^2) r := by
  refine ((const ((n:ℂ)^2) r).add ((radius r).cmul ((l:ℂ)^2))).congr ?_
  ring

/-- When a second-order row contains the logarithmic derivative of N, divide
the first derivative by N before pairing. -/
lemma ratio {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hf : EulerAt f u r)
    (h : u = waveN n l ((r:ℂ)^2)*v + (r:ℂ)^2*waveA n l ((r:ℂ)^2)*f r) :
    EulerAt (fun t => f t / waveN n l ((t:ℂ)^2)) v r := by
  have hnz := waveN_ne hn l r
  refine (hf.div (N n l r) hnz).congr ?_
  rw [h, waveA]
  field_simp
  <;> ring

end EulerAt
end Pipeflow
