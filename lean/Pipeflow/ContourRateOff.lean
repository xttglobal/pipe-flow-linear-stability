/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRates
import Mathlib.Analysis.Complex.SqrtDeriv

/-! # Rates of the off-diagonal, diagonal and Bernstein correction terms -/
noncomputable section
namespace Pipeflow.Contour
open ComplexConjugate

def offRate (n : ℕ) (l t τ : ℝ) (dx : ℂ) (df dτ : ℝ) : ℂ :=
  let N := waveN n l (path n l t)
  let dN := (l:ℂ)^2 * dx
  let u := Complex.sqrt N
  let du := u⁻¹ / 2 * dN
  let m := Real.sqrt (mSq n l t)
  let a := Complex.I * (τ * (1 - weight n l t) : ℝ)
  let da := Complex.I * (dτ * (1 - weight n l t) + τ * (-df) : ℝ)
  let b := (m:ℂ) * N
  let db := ((l^2 / (2*m) : ℝ) : ℂ) * N + m * dN
  13/10 * (-du / u^2 + (da * b - a * db) / b^2)

def diagRate (n : ℕ) (l t : ℝ) (dx : ℂ) (df : ℝ) : ℝ :=
  let N := waveN n l (path n l t)
  let dN := (l:ℂ)^2 * dx
  let dnorm := 2 * (dN * conj N).re / (2 * ‖N‖)
  (-3/4 * df * ‖N‖ - (-3/4 * weight n l t) * dnorm) / ‖N‖^2

private theorem waveN_slit {n : ℕ} {l t : ℝ} (hn : 1 ≤ n) (ht : 0 < t) :
    0 < mSq n l t ∧ waveN n l (path n l t) ∈ Complex.slitPlane := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < mSq n l t := by unfold mSq; positivity
  refine ⟨hm, Or.inl ?_⟩
  simpa [waveN, mSq, pow_two] using hm

theorem hasOff {n : ℕ} {l t : ℝ} {s : Set ℝ} {τ : ℝ → ℝ} {dx : ℂ} {df dτ : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (hx : HasDerivWithinAt (path n l) dx s t)
    (hf : HasDerivWithinAt (weight n l) df s t) (hτ : HasDerivWithinAt τ dτ s t) :
    HasDerivWithinAt (fun r => off n l r (τ r)) (offRate n l t (τ t) dx df dτ) s t := by
  obtain ⟨hm, hslit⟩ := waveN_slit (l := l) hn ht
  have hne := Complex.slitPlane_ne_zero hslit
  have hN := (hx.const_mul ((l:ℂ)^2)).const_add ((n:ℂ)^2)
  have hu := (Complex.hasDerivAt_sqrt hslit).comp_hasDerivWithinAt t hN
  rw [neg_div, Complex.cpow_neg, one_div] at hu
  have hu₀ : Complex.sqrt (waveN n l (path n l t)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  have hm' : HasDerivWithinAt (mSq n l) (l^2) s t := by
    have hr := ((hasDerivWithinAt_id t s).const_mul (l^2)).const_add ((n:ℝ)^2)
    rw [mul_one] at hr
    exact hr
  have ha := (hτ.mul (hf.const_sub 1)).ofReal_comp.const_mul Complex.I
  have hb := (hm'.sqrt hm.ne').ofReal_comp.mul hN
  have hb₀ := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne') hne
  exact ((hu.inv hu₀).add (ha.div hb hb₀)).const_mul (13/10)

theorem hasDiag {n : ℕ} {l t : ℝ} {s : Set ℝ} {dx : ℂ} {df : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (hx : HasDerivWithinAt (path n l) dx s t)
    (hf : HasDerivWithinAt (weight n l) df s t) :
    HasDerivWithinAt (diag n l) (diagRate n l t dx df) s t := by
  have hne := Complex.slitPlane_ne_zero (waveN_slit (l := l) hn ht).2
  have hN := (hx.const_mul ((l:ℂ)^2)).const_add ((n:ℂ)^2)
  have hnrm := norm_ne_zero_iff.mpr hne
  have hd := hN.norm_sq.sqrt (pow_ne_zero 2 hnrm)
  simp only [Real.sqrt_sq (norm_nonneg _), Complex.inner] at hd
  exact (hf.const_mul (-3/4)).div hd hnrm

/-- The power rule in both factors remains valid at 0 and 1. -/
def bernRate (m j : ℕ) (z dz : ℝ) : ℝ :=
  Nat.choose m j * (j * z^(j-1) * dz) * (1-z)^(m-j) +
    Nat.choose m j * z^j * ((m-j : ℕ) * (1-z)^(m-j-1) * (-dz))

private theorem hasBern {s : Set ℝ} {t : ℝ} (m j : ℕ) {z : ℝ → ℝ} {dz : ℝ}
    (hz : HasDerivWithinAt z dz s t) :
    HasDerivWithinAt (fun r => bern m j (z r)) (bernRate m j (z t) dz) s t :=
  ((hz.pow j).const_mul (Nat.choose m j : ℝ)).mul ((hz.const_sub 1).pow (m-j))

def correctionRate (j : ℕ) (c y z dy dz : ℝ) : ℝ :=
  let r : ℕ := if 0 ≤ c then 3 else 0
  let s : ℕ := if 0 ≤ c then 3 else 2
  let data := if 0 ≤ c then poscoef else negcoef
  let u := y^2 / (y^2+c^2)
  let dy₂ := 2 * y * dy
  let du := (dy₂ * (y^2+c^2) - y^2 * dy₂) / (y^2+c^2)^2
  ∑ a ∈ Finset.range (r+1), ∑ b ∈ Finset.range s,
    let k := data[((j*(r+1)+a)*s+b)]?.getD 0
    k * bernRate r a u du * bern s (b+1) z + k * bern r a u * bernRate s (b+1) z dz

theorem hasCorrection {s : Set ℝ} {t : ℝ} (j : ℕ) (c : ℝ) {y z : ℝ → ℝ} {dy dz : ℝ}
    (h : 0 < y t) (hy : HasDerivWithinAt y dy s t) (hz : HasDerivWithinAt z dz s t) :
    HasDerivWithinAt (fun r => correction j c (y r) (z r))
      (correctionRate j c (y t) (z t) dy dz) s t := by
  have hy₂ : HasDerivWithinAt (fun r => y r ^ 2) (2 * y t * dy) s t := by
    simpa using hy.fun_pow 2
  have hu := hy₂.fun_div (hy₂.add_const (c^2)) (by positivity)
  unfold correction correctionRate
  dsimp only
  refine HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ => ?_
  exact ((hasBern _ a hu).const_mul _).mul (hasBern _ (b+1) hz)

end Pipeflow.Contour
