/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRates

/-! # Rate of the fast denominator and of the inverse match parameter -/

noncomputable section
namespace Pipeflow.Contour
open Set

def fastSq (n : ℕ) (l c t : ℝ) : ℝ :=
  let y := 1-t
  let y₀ := 1-join n l
  mSq n l t * ((y+|c|)/(y₀+|c|)) * (2/5+38/5*(Real.sqrt (y/y₀))^3)^2

def fastRate (n : ℕ) (l c t : ℝ) : ℝ :=
  let y := 1-t
  let y₀ := 1-join n l
  let a := (y+|c|)/(y₀+|c|)
  let da := -1/(y₀+|c|)
  let b := Real.sqrt (y/y₀)
  let db := (-1/y₀)/(2*b)
  let u := 2/5+38/5*b^3
  let du := 38/5*(3*b^2*db)
  (l^2*a + mSq n l t*da)*u^2 + mSq n l t*a*(2*u*du)

def inverseRate (κ c y : ℝ) : ℝ :=
  let a := Real.sqrt (κ*(y+|c|))
  let da := (κ * -1) / (2*a)
  (-(-1*a + y*da)) / (lambda κ c y)^2

lemma ms_pos {n : ℕ} (l : ℝ) {t : ℝ} (hn : 1 ≤ n) (ht : 0 < t) : 0 < mSq n l t := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold mSq
  positivity

lemma gap_pos (n : ℕ) (l : ℝ) : 0 < 1 - join n l :=
  sub_pos.mpr ((join_bounds n l).2.trans_lt (by norm_num))

lemma fast_pos {n : ℕ} {l c t : ℝ} (hn : 1 ≤ n) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < fastSq n l c t := by
  have hm := ms_pos l hn ht.1
  have hy := sub_pos.mpr ht.2
  have hy₀ := gap_pos n l
  unfold fastSq
  dsimp only
  positivity

variable {s : Set ℝ} {t : ℝ}

lemma hasMSq (n : ℕ) (l : ℝ) : HasDerivWithinAt (mSq n l) (l^2) s t := by
  have hd := (((hasDerivWithinAt_id t s).const_mul (l^2)).const_add ((n:ℝ)^2))
  rw [mul_one] at hd
  exact hd

lemma hasFast (n : ℕ) (l c : ℝ) (ht : t < 1) :
    HasDerivWithinAt (fastSq n l c) (fastRate n l c t) s t := by
  have hy := (hasDerivWithinAt_id t s).const_sub (1:ℝ)
  let y₀ := 1-join n l
  have ha := (hy.add_const |c|).div_const (y₀+|c|)
  have h0 : (1-t)/y₀ ≠ 0 := (div_pos (sub_pos.mpr ht) (gap_pos n l)).ne'
  have hb := (hy.div_const y₀).sqrt h0
  have hu := (((hb.fun_pow 3).const_mul (38/5)).const_add (2/5)).fun_pow 2
  have h := ((hasMSq n l).fun_mul ha).fun_mul hu
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  exact h

lemma hasInverse {κ : ℝ} (c : ℝ) (hk : 0 < κ) (ht : t < 1) :
    HasDerivWithinAt (fun r : ℝ => (lambda κ c (1-r))⁻¹) (inverseRate κ c (1-t)) s t := by
  have hy := (hasDerivWithinAt_id t s).const_sub (1:ℝ)
  have h0 : 0 < κ*(1-t+|c|) := mul_pos hk (add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (abs_nonneg c))
  have ha := ((hy.add_const |c|).const_mul κ).sqrt h0.ne'
  exact (hy.fun_mul ha).inv (mul_pos (sub_pos.mpr ht) (Real.sqrt_pos.mpr h0)).ne'

end Pipeflow.Contour
