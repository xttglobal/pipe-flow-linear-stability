/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.CompactMatch
import Pipeflow.PairDensities
import Pipeflow.WaveReduction
import Pipeflow.SpectralReduction
import Pipeflow.Symmetry
import Pipeflow.TinyProduct
import Pipeflow.SpeedBound
import Pipeflow.FrequencyWidth

/-! # Reduction to the three ranges of the neutral problem -/
namespace Pipeflow
open Set Filter

private lemma farSpeed {c : ℝ} (h : 3 < |c|) : 2 ≤ speedDistance c := by
  apply le_max_of_le_right
  rcases lt_abs.mp h with h | h
  · exact le_max_of_le_right (by linarith only [h])
  · exact le_max_of_le_left (by linarith only [h])

lemma neutralSpeed {s : ℂ} {l : ℝ} (hl : 0 < l) (hs : s.re = 0) :
    ∃ c : ℝ, s = -Complex.I * l * c := by
  refine ⟨-s.im / l, ?_⟩
  apply Complex.ext
  · simp [hs]
  · simp
    field_simp

theorem excludeNeutral
    (hnum : ∀ R : ℝ, 0 < R → ∀ a n s, Eigen R a n s →
      s.re ≤ 1 - dissipation a n / R ∧ |s.im| ≤ |a| + 1)
    (hregular : ∀ R : ℝ, 0 < R → ∀ a n s, Eigen R a n s → RadialEigen R a n s)
    (hbase : ∀ R : ℝ, 0 < R → R ≤ 81 → ∀ a n s, n ≠ 0 → Eigen R a n s → s.re < 0)
    (haxis : ∀ R l c : ℝ, 0 < R → 0 < l → l^3 ≤ l*R →
      ¬ RadialEigen R l 0 (-Complex.I * l * c))
    (hpairs : ∀ (n : ℕ) (l κ c : ℝ), 1 ≤ n → 0 < l → 0 < κ → ∀ Y Ω W,
      SixMode n l κ c Y Ω W → (∃ r ∈ Ioo (0:ℝ) 1, W r ≠ 0) →
      ∃ w u A : ℝ, (n:ℝ) ≤ w ∧ 0 ≤ u ∧ A = 4*κ + 4*l^2*w/n ∧
        (n:ℝ)*w^2 ≤ κ+u*w ∧ ((n:ℝ)^2+l^2)*u ≤ A ∧
        (dirichletSq n+l^2)*u ≤ A ∧ (n:ℝ)^2*dirichletSq n ≤ ((n:ℝ)^2+l^2)*w^2 ∧
        -2/(n:ℝ)^2 - u*w/(n*κ) ≤ c ∧ c ≤ 1 + u*w/(n*κ) ∧
        (0 < speedDistance c → κ*speedDistance c*u ≤ A + (l/n)*Real.sqrt (A*u)))
    (hcont : ∀ (n : ℕ) (l κ c : ℝ), 1 ≤ n → 0 < l → 0 < κ → ∀ Y Ω W,
      SixMode n l κ c Y Ω W → ∃ q, ContinuedSix n l κ c Y Ω W q)
    (hboxes : ∃ boxes : Fin 37554 → ParameterBox,
      (∀ (n : ℕ) (l κ c w u A : ℝ), 1 ≤ n → n ≤ 35 → 0 < l →
        5764607523034235/576460752303423488 ≤ κ → κ ≤ 10000 → 81*l < κ →
        l^3 ≤ κ → l*dissipation l n ≤ κ → (n:ℝ) ≤ w → 0 ≤ u →
        A = 4*κ + 4*l^2*w/n → (n:ℝ)*w^2 ≤ κ+u*w → (dirichletSq n+l^2)*u ≤ A →
        (n:ℝ)^2*dirichletSq n ≤ ((n:ℝ)^2+l^2)*w^2 →
        -2/(n:ℝ)^2 - u*w/(n*κ) ≤ c → c ≤ 1 + (if n = 1 then 1/16 else 0) + u*w/(n*κ) →
        (0 < speedDistance c → κ*speedDistance c*u ≤ A + (l/n)*Real.sqrt (A*u)) →
        ∃ i, (boxes i).contains n κ (l^2) c) ∧
      (∀ i (n : ℕ) (l κ c : ℝ), 0 ≤ l → (boxes i).contains n κ (l^2) c →
        ∀ v ∈ regularPlane n l κ c ∩ wallPlane n l κ c, v = 0))
    (hlarge : ∀ (n : ℕ) (l κ c : ℝ), 1 ≤ n → 0 < l → 10000 ≤ κ →
      (Real.sqrt ((n:ℝ)^2 + l^2))^3 < (189/100 : ℝ)^3 * κ → |c| ≤ 3 →
      ∀ Y Ω W q, SixMode n l κ c Y Ω W → ContinuedSix n l κ c Y Ω W q → False)
    (R : ℝ) (hR : 1 < R) (a : ℝ) (j : ℤ) (s : ℂ) (ha : 0 < |a|)
    (hs : Eigen R a j s) (he : s.re = 0) : False := by
  have hr : 0 < R := by linarith only [hR]
  obtain ⟨z, hz, hz0⟩ := eigenSymmetry (hregular R hr _ _ _ hs)
  obtain ⟨c, hc⟩ := neutralSpeed ha (hz0.trans he)
  have hk := mul_pos ha hr
  have hd : dissipation |a| j.natAbs ≤ R := by
    have := (hnum R hr _ _ _ hs).1
    rw [he] at this
    have hd' : dissipation a j ≤ R := (div_le_one hr).mp (by linarith only [this])
    simpa only [dissipation, sq_abs, Int.natAbs_natCast] using hd'
  have hl : |a|^3 ≤ |a| * R := by
    have hb : |a|^2 ≤ dissipation |a| j.natAbs := le_add_of_nonneg_right
      (le_max_of_le_right (sq_nonneg _))
    rw [pow_succ', sq]
    exact mul_le_mul_of_nonneg_left (by simpa [sq] using hb.trans hd) ha.le
  rw [hc] at hz
  generalize hnj : j.natAbs = n at hz hd
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero] at hz
    exact haxis R _ c hr ha hl hz
  have h81 : 81 < R := by
    by_contra! h
    exact (hbase R hr h a j s (by omega) hs).ne he
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨Y, Ω, W, hm, hW⟩ := reduceWave hr ha hn1 hz
  obtain ⟨q, hq⟩ := hcont n _ _ _ hn1 ha hk Y Ω W hm
  obtain ⟨w, u, A, hw, hu, hA, hw2, hforce, hj, hwj, hlow, hupp, hi⟩ :=
    hpairs n _ _ _ hn1 ha hk Y Ω W hm hW
  obtain ⟨hkmin, hu2⟩ := tinyProduct hn' ha.le hk hl hw hu hw2 (hforce.trans_eq hA)
  have hcut := fun h => angularCut h hw hk.le hw2 hu2
  rcases le_total (|a| * R) 10000 with hk' | hk'
  · have hn34 : n ≤ 34 := by
      by_contra! h
      have h35 : 35 ≤ (n:ℝ) := by exact_mod_cast (show 35 ≤ n by omega)
      linarith only [hcut (by linarith only [h35]), hk',
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 35) h35 3]
    obtain ⟨boxes, htile, hmatch⟩ := hboxes
    refine compactMatch hmatch ha hm hq (htile n _ _ c w u A hn1 (by omega)
      (by exact ha) ((by norm_num : (5764607523034235:ℝ)/576460752303423488 ≤ 11/1000).trans
      hkmin.le) hk' ?_ hl (mul_le_mul_of_nonneg_left hd ha.le) hw hu hA hw2 hj hwj hlow ?_ hi)
    · rw [mul_comm (81:ℝ)]
      exact mul_lt_mul_of_pos_left h81 ha
    · split <;> linarith only [hupp]
  · have hn3 : (n:ℝ)^3 < 4*(|a| * R) := by
      by_cases h : 34 ≤ n
      · exact hcut (by exact_mod_cast h)
      have h33 : (n:ℝ) ≤ 33 := by exact_mod_cast (show n ≤ 33 by omega)
      linarith only [hk', pow_le_pow_left₀ (Nat.cast_nonneg n) h33 3]
    have hc2 : |c| ≤ 2 + u*w/((n:ℝ)*(|a| * R)) := by
      have ht := div_le_self (by norm_num : (0:ℝ) ≤ 2) (one_le_pow₀ hn' (n := 2))
      rw [neg_div] at hlow
      exact abs_le.mpr ⟨by linarith only [ht, hlow], by linarith only [hupp]⟩
    refine hlarge n _ _ c hn1 ha hk' (frequencyWidth hn' ha.le hk' hn3 hl)
      (speedBound hn' ha.le hk' hl ((Nat.cast_nonneg n).trans hw) hu hA hw2 hc2 ?_) Y Ω W q hm hq
    intro h
    have hd2 := farSpeed h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hk.le) hu).trans
      (hi (lt_of_lt_of_le (by norm_num) hd2))

end Pipeflow
