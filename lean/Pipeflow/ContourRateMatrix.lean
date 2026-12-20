/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRateForm
import Pipeflow.ContourRateOff
import Pipeflow.ContourRatePath
import Pipeflow.ContourRateFast

/-! # The finite quadratic tests in physical variables

The matrix arguments are the six entries u and their six derivatives v with
respect to the complex coordinate. The six linear equations SixAt fix v.
The Boolean selects a side at a change of polynomial piece. -/

noncomputable section
namespace Pipeflow.Contour
open Set

def firstMatrix (n : ℕ) (l κ c t : ℝ) (b : Bool) (u v : SixState) : ℝ :=
  let dx := speed₁ n l
  let df := weightRate n l t b
  formRate n l κ c t (64*mSq n l t) (-3/4 * weight n l t)
    (off n l t (tau n l)) (diag n l t) u
    dx df (64*l^2) (-3/4*df) (offRate n l t (tau n l) dx df 0)
    (diagRate n l t dx df) (dx • v)

theorem hasFirst {n : ℕ} {l κ c t : ℝ} {b : Bool} {q : ℂ → SixState} {v : SixState}
    (hn : 1 ≤ n) (hk : 0 ≤ κ) (ht : t ∈ Ioc 0 (join n l))
    (h : b = true → t < join n l) (hq : HasDerivAt q v (path n l t)) :
    HasDerivWithinAt (first n l κ c q) (firstMatrix n l κ c t b (q (path n l t)) v)
      (side b t) t := by
  have hx := hasPath₁ ht.2 h
  have hf := hasWeight n l t b
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans ((join_bounds n l).2.trans (by norm_num))⟩
  have h0 : 64*mSq n l t ≠ 0 := mul_ne_zero (by norm_num) (ms_pos l hn ht.1).ne'
  exact hasForm (c := c) hn hk ht' h0 hx hf ((hasMSq n l).const_mul 64)
    (hf.const_mul (-3/4)) (hasOff hn ht.1 hx hf (hasDerivWithinAt_const t _ (tau n l)))
    (hasDiag hn ht.1 hx hf) (hasSolution hq hx)

def wide (K y v : ℝ) : ℝ := if 10000 ≤ K then 4*(1-2*y)*(1/128-v) else 0
def wideRate (K y v dv : ℝ) : ℝ :=
  if 10000 ≤ K then 4*(-(2 * -1))*(1/128-v) + 4*(1-2*y)*(-dv) else 0

private theorem hasWide {s : Set ℝ} {t : ℝ} (K : ℝ) {v : ℝ → ℝ} {dv : ℝ}
    (hv : HasDerivWithinAt v dv s t) :
    HasDerivWithinAt (fun r => wide K (1-r) (v r)) (wideRate K (1-t) (v t) dv) s t := by
  by_cases h : 10000 ≤ K
  · simp only [wide,wideRate,if_pos h]
    have hy := (hasDerivWithinAt_id t s).const_sub (1:ℝ)
    exact (((hy.const_mul 2).const_sub 1).const_mul 4).fun_mul (hv.const_sub (1/128))
  · simp only [wide,wideRate,if_neg h]
    exact hasDerivWithinAt_const _ _ _

def secondMatrix (n : ℕ) (l κ c t : ℝ) (b : Bool) (u du : SixState) : ℝ :=
  let j := join n l
  let y := 1-t
  let y₀ := 1-j
  let v := (lambda κ c y)⁻¹
  let dv := inverseRate κ c y
  let δ := v - (lambda κ c y₀)⁻¹
  let K := kSq n l
  let df := weightRate n l t b
  let Q := formRate n l κ c t (fastSq n l c t)
  if 3 ≤ K then
    Q (-3/4*weight n l t + 13/2*(1/y-2)/K - wide K y v)
      (off n l t (33/10*y)) (diag n l t*(7/20+13/10*y) + 3/4*δ/K) u
      speed₂ df (fastRate n l c t)
      (-3/4*df + 13/2*(1/y^2)/K - wideRate K y v dv)
      (offRate n l t (33/10*y) speed₂ df (33/10 * -1))
      (diagRate n l t speed₂ df*(7/20+13/10*y) + diag n l t*(13/10 * -1) + 3/4*dv/K)
      (speed₂ • du)
  else
    let z := 1-y/y₀
    let dz := -(-1/y₀)
    let C := fun i => correction i c y z
    let dC := fun i => correctionRate i c y z (-1) dz
    let A := -3/4*y₀*weight n l j+C 0/K
    Q (A/y) (off n l j (tau n l) + (C 1 + Complex.I*C 2)/(K:ℂ))
      (diag n l j + (-3/200*z+y/Real.sqrt K*C 3+3/4*δ)/K) u
      speed₂ df (fastRate n l c t) ((dC 0/K*y - A*(-1))/y^2)
      ((dC 1 + Complex.I*dC 2)/(K:ℂ))
      ((-3/200*dz+(-1/Real.sqrt K*C 3+y/Real.sqrt K*dC 3)+3/4*dv)/K)
      (speed₂ • du)

theorem hasSecond {n : ℕ} {l κ c t : ℝ} {b : Bool} {q : ℂ → SixState} {v : SixState}
    (hn : 1 ≤ n) (hk : 0 < κ) (ht : t ∈ Ico (join n l) 1)
    (h : b = false → join n l < t) (hq : HasDerivAt q v (path n l t)) :
    HasDerivWithinAt (second n l κ c q) (secondMatrix n l κ c t b (q (path n l t)) v)
      (side b t) t := by
  have hx := hasPath₂ ht.1 h
  have hf := hasWeight n l t b
  have ht0 := (join_pos n l).trans_le ht.1
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht0,ht.2.le⟩
  let K := kSq n l
  let y₀ := 1-join n l
  have h0 : fastSq n l c t ≠ 0 := (fast_pos hn ⟨ht0,ht.2⟩).ne'
  have hy := (hasDerivWithinAt_id t (side b t)).const_sub (1:ℝ)
  have hv := hasInverse (s := side b t) c hk ht.2
  have hδ := hv.sub_const ((lambda κ c y₀)⁻¹)
  have hy0 := sub_pos.mpr ht.2
  have hu := hasSolution hq hx
  change HasDerivWithinAt (fun r => second n l κ c q r) _ _ _
  by_cases hK : 3 ≤ kSq n l
  · simp only [second,secondMatrix,if_pos hK]
    have hi : HasDerivWithinAt (fun r : ℝ => 1/(1-r)) (1/(1-t)^2) (side b t) t := by
      simpa using (hasDerivWithinAt_const t (side b t) (1:ℝ)).fun_div hy hy0.ne'
    have hp := ((hf.const_mul (-3/4)).add (((hi.sub_const 2).const_mul (13/2)).div_const K)).sub
      (hasWide K hv)
    have he := ((hasDiag hn ht0 hx hf).fun_mul ((hy.const_mul (13/10)).const_add (7/20))).add
      ((hδ.const_mul (3/4)).div_const K)
    exact hasForm (c := c) hn hk.le ht' h0 hx hf (hasFast n l c ht.2) hp
      (hasOff hn ht0 hx hf (hy.const_mul (33/10))) he hu
  · simp only [second,secondMatrix,if_neg hK]
    have hz := (hy.div_const y₀).const_sub 1
    have hC (i : ℕ) := hasCorrection i c hy0 hy hz
    have hp := (((hC 0).div_const K).const_add (-3/4*y₀*weight n l (join n l))).fun_div hy hy0.ne'
    have ho := (((hC 1).ofReal_comp.add ((hC 2).ofReal_comp.const_mul Complex.I)).div_const
      (K:ℂ)).const_add (off n l (join n l) (tau n l))
    have he := ((((hz.const_mul (-3/200)).add ((hy.div_const (Real.sqrt K)).fun_mul (hC 3))).add
      (hδ.const_mul (3/4))).div_const K).const_add (diag n l (join n l))
    exact hasForm (c := c) hn hk.le ht' h0 hx hf (hasFast n l c ht.2) hp ho he hu

end Pipeflow.Contour
