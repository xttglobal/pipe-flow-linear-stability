/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The wall matrix evaluated by the independent energy checker -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Matrix

/-- Nonnegative frequency endpoints in order of increasing angular index. -/
def endpoint : ℕ → ℝ
  | 1 | 2 | 3 => 874/100
  | 4 => 856/100
  | 5 => 813/100
  | 6 => 756/100
  | 7 => 679/100
  | 8 => 575/100
  | 9 => 425/100
  | _ => 1

/-- Entries in the checker at step k, including the preceding radial
coefficient and the next azimuthal coefficient. -/
structure Row where
  prev : ℂ
  a : ℂ
  b : ℂ
  next : ℂ
  c : ℂ
  d : ℂ

def sigma (a t : ℝ) : ℂ := (t:ℂ) + (a:ℂ)^2/81

def start (n : ℕ) (a t : ℝ) (v : Fin 3 → ℂ) : Row :=
  let b₁ := -(((n:ℂ)+1)*v 0 + Complex.I*a*v 2)
  ⟨0, v 0, v 1, b₁, v 2, 2/81*b₁ - sigma a t*v 1/(2*n)⟩

def step (n : ℕ) (a t : ℝ) (k : ℕ) (p : Row) : Row :=
  let l := (k:ℂ)
  let h := l+n
  let s := sigma a t
  let c := (Complex.I*a*p.d - (p.prev+p.b)/2 + s*p.c)/(4/81*l*h)
  let R₁ := s*p.a-p.c
  let R₂ := s*p.next-p.c + 4/81*Complex.I*a*h*c
  let A := (h*R₁-l*R₂)/(8/81*l*h*(h+1))
  let D := -(h*R₁+l*R₂)/(4*l*h)
  let B := -((h+1)*A+Complex.I*a*c)/(l+1)
  ⟨p.a,A,p.next,B,c,D⟩

/-- For n ≥ 1 the free data are the three leading velocity coefficients. -/
def row (n : ℕ) (a t : ℝ) (v : Fin 3 → ℂ) : ℕ → Row
  | 0 => start n a t v
  | k+1 => step n a t (k+1) (row n a t v k)

def unitRow (n : ℕ) (a t : ℝ) (j : Fin 3) : ℕ → Row :=
  row n a t (Pi.single j 1)

def wall (n : ℕ) (a t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    let s := unitRow n a t j
    ![∑' k, (s k).a, (s 0).b + ∑' k, (s k).next, ∑' k, (s k).c] i

variable {n k : ℕ} {a t : ℝ}

lemma initial (hn : 1 ≤ n) (v : Fin 3 → ℂ) :
    let p := start n a t v
    ((n:ℂ)+1)*p.a + p.next + Complex.I*a*p.c = 0 ∧
    4*(n:ℂ)*p.next = 81*(sigma a t*p.b + 2*n*p.d) := by
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  dsimp [start]
  constructor
  · ring
  · field_simp
    ring

/-- The four scalar relations before solving for the next row. -/
lemma recurrence (hk : 1 ≤ k) (p : Row) :
    let q := step n a t k p
    let l := (k:ℂ)
    let h := l+n
    (h+1)*q.a+(l+1)*q.next+Complex.I*a*q.c = 0 ∧
    4*l*(h+1)*q.a = 81*(sigma a t*p.a-p.c+2*l*q.d) ∧
    4*(l+1)*h*q.next = 81*(sigma a t*p.next-p.c+2*h*q.d) ∧
    8*l*h*q.c = 81*(2*Complex.I*a*p.d-(p.prev+p.b)+2*sigma a t*p.c) := by
  have hnz : (k:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hh : (k:ℂ)+n ≠ 0 := by exact_mod_cast (show k+n ≠ 0 by omega)
  have h₁ : (k:ℂ)+n+1 ≠ 0 := by exact_mod_cast (show k+n+1 ≠ 0 by omega)
  have h₂ : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1 ≠ 0 by omega)
  let q := step n a t k p
  let l := (k:ℂ)
  let h := l+n
  let R₁ := sigma a t*p.a-p.c
  let R₂ := sigma a t*p.next-p.c+4/81*Complex.I*a*h*q.c
  have e₁ : 8/81*l*h*(h+1)*q.a = h*R₁-l*R₂ := by
    exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (8/81:ℂ) ≠ 0) hnz) hh) h₁)
  have e₂ : 4*l*h*q.d = -(h*R₁+l*R₂) := by
    exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hnz) hh)
  have e₃ : (l+1)*q.next = -((h+1)*q.a+Complex.I*a*q.c) := mul_div_cancel₀ _ h₂
  have e₄ : 4/81*l*h*q.c = Complex.I*a*p.d - (p.prev+p.b)/2 + sigma a t*p.c :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num : (4/81:ℂ) ≠ 0) hnz) hh)
  change (h+1)*q.a + (l+1)*q.next+Complex.I*a*q.c = 0 ∧
    4*l*(h+1)*q.a = 81*(sigma a t*p.a-p.c+2*l*q.d) ∧
    4*(l+1)*h*q.next = 81*(sigma a t*p.next-p.c+2*h*q.d) ∧
    8*l*h*q.c = 81*(2*Complex.I*a*p.d-(p.prev+p.b)+2*sigma a t*p.c)
  unfold R₁ R₂ at e₁ e₂
  refine ⟨by linear_combination e₃,?_,?_,by linear_combination 162*e₄⟩
  · apply mul_left_cancel₀ (show h ≠ 0 from hh)
    linear_combination 81/2*e₁ - 81/2*e₂
  · apply mul_left_cancel₀ (show l ≠ 0 from hnz)
    linear_combination -81/2*e₁ - 81/2*e₂ + 4*l*h*e₃

end Pipeflow.EnergyMargin
