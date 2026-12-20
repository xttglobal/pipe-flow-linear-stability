/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.Statement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Cartesian derivatives on the signed radius -/

noncomputable section
namespace Pipeflow.RegularCart

open Set Filter Complex
open scoped ContDiff Topology

def ray (r : ℝ) : DiscPoint := ![r, 0]
def tr (f : DiscPoint → ℂ) (r : ℝ) : ℂ := f (ray r)

def D (i : Fin 2) (f : DiscPoint → ℂ) (x : DiscPoint) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

def spin (f : DiscPoint → ℂ) (x : DiscPoint) : ℂ :=
  (x 0 : ℂ) * D 1 f x - (x 1 : ℂ) * D 0 f x

theorem disc_open : IsOpen unitDisc :=
  isOpen_lt (by fun_prop : Continuous fun x : DiscPoint => x 0 ^ 2 + x 1 ^ 2) continuous_const

theorem ray_mem {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : ray r ∈ unitDisc := by
  simp only [unitDisc, ray, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [hr.1, hr.2]

variable {f g : DiscPoint → ℂ}

theorem smooth_D (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_tr (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (tr f) := by
  change ContDiff ℝ ∞ (f ∘ ray)
  apply hf.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [ray] <;> fun_prop

theorem tr_deriv (hf : ContDiff ℝ ∞ f) : deriv (tr f) = tr (D 0 f) := by
  funext r
  have hd : HasDerivAt ray (Pi.single 0 1) r := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [ray] using hasDerivAt_id' r
    · simpa [ray] using hasDerivAt_const r (0 : ℝ)
  exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r hd).deriv

theorem tr_deriv₂ (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (tr f)) = tr (D 0 (D 0 f)) := by
  rw [tr_deriv hf, tr_deriv (smooth_D hf 0)]

theorem spin_eigen {j : ℤ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ a, ∀ x ∈ unitDisc, f (rotate a x) = exp (I * j * a) * f x)
    {x : DiscPoint} (hx : x ∈ unitDisc) : spin f x = I * j * f x := by
  have hrot : HasDerivAt (fun a => rotate a x)
      (x 0 • (Pi.single (1 : Fin 2) (1 : ℝ)) - x 1 • Pi.single 0 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [rotate] using! ((Real.hasDerivAt_cos 0).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 1))
    · simpa [rotate] using! ((Real.hasDerivAt_sin 0).mul_const (x 0)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 1))
  have hzero : rotate 0 x = x := by ext i; fin_cases i <;> simp [rotate]
  have hd := ((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hrot hzero.symm
  have he := ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (I * j)).cexp).mul_const (f x))
  have heq : (f ∘ fun a => rotate a x) = fun a : ℝ => exp (I * j * a) * f x :=
    funext fun a => h a x hx
  rw [heq] at hd
  simpa [map_sub, map_smul, Complex.real_smul, spin, D] using hd.unique he

theorem spin_ray {r : ℝ} : spin f (ray r) = (r : ℂ) * D 1 f (ray r) := by
  simp [spin, ray]

theorem y_deriv (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (fun t : ℝ => f ![r, t]) (D 1 f (ray r)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (![r, t] : DiscPoint)) (Pi.single 1 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using hasDerivAt_const (0 : ℝ) r
    · simpa using hasDerivAt_id' (0 : ℝ)
  exact ((hf.differentiable (by simp) (ray r)).hasFDerivAt).comp_hasDerivAt 0 hd

/-- Differentiating the angular generator transversely at the signed radius
introduces the derivative of the moving frame. -/
theorem spin_second (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : EqOn (spin f) g unitDisc) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    (r : ℂ) * D 1 (D 1 f) (ray r) - D 0 f (ray r) = D 1 g (ray r) := by
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, (![r, t] : DiscPoint) ∈ unitDisc := by
    have hc : Continuous fun t : ℝ => (![r, t] : DiscPoint) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact hc.continuousAt (disc_open.mem_nhds (ray_mem hr))
  have he : (fun t : ℝ => g ![r, t]) =ᶠ[𝓝 0]
      (fun t : ℝ => (r : ℂ) * D 1 f ![r, t] - (t : ℂ) * D 0 f ![r, t]) :=
    hmem.mono fun _ ht => (h ht).symm
  have hd := ((y_deriv (smooth_D hf 1) r).const_mul (r : ℂ)).sub
    ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul (y_deriv (smooth_D hf 0) r))
  simpa [ray] using (hd.congr_of_eventuallyEq he).unique (y_deriv hg r)

theorem D_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (x : DiscPoint) :
    D i (fun y => f y + g y) x = D i f x + D i g x := by
  rw [D, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem D_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) (x : DiscPoint) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  rw [D, fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem D_mul (hf : ContDiff ℝ ∞ f) (i : Fin 2) (c : ℂ) (x : DiscPoint) :
    D i (fun y => c * f y) x = c * D i f x := by
  change fderiv ℝ (fun y => c • f y) x _ = _
  rw [fderiv_fun_const_smul (hf.differentiable (by simp) x)]
  rfl

end Pipeflow.RegularCart
