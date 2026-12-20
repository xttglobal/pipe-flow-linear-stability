/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginRayleigh
import Mathlib.Topology.Order.IntermediateValue

/-! # Continuity and crossing by transport of solenoidal trials -/

namespace Pipeflow.EnergyMargin
open Set MeasureTheory
variable {a b x y : ℝ} {n : ℤ}

/-- The one-sided estimate only tests the maximizing field at the first
frequency. Clipping at −1 keeps the comparison constant independent of n. -/
private lemma compare_top (ha : a ∈ Icc (0:ℝ) 9) (hb : b ∈ Icc (0:ℝ) 9)
    (hn : 1 ≤ (n:ℝ)) (hn' : (n:ℝ)^2 ≤ 100) (hd : |a-b| ≤ 1)
    (hx : EnergyEigen a n x) (hy : EnergyEigen b n y)
    (hmax : ∀ u v w, EnergyTrial b n u v w →
      IntervalIntegrable (energyCost b n y u v w) volume 0 1 →
      0 ≤ ∫ r in (0:ℝ)..1, energyCost b n y u v w r) :
    max (-1) x ≤ max (-1) y + 4000*|a-b| := by
  have hd0 := abs_nonneg (a-b)
  have ht : max (-1) y ∈ Icc (-1:ℝ) 1 :=
    ⟨le_max_left _ _,max_le (by norm_num) (by linarith only [(balance hy).1])⟩
  refine max_le (by linarith only [ht.1,hd0]) ?_
  obtain ⟨u,v,w,p,h,hp,hne,hF⟩ := (balance hx).2
  obtain ⟨hk,hk'⟩ := shift_parameter hn a b
  have hs := shifted h hk
  have hK : (1+5*|a-b|)*81*(x-max (-1) y) - 4000*|a-b| ≤ 0 := by
    refine compare_cost h hp hne hs (hmax _ _ _ hs) hF (1+5*|a-b|) ?_
    intro r hr
    have h₁ := shift_cost h ha hb ht hn' hk' hd hr
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right (-1) y) (mul_nonneg hr.1.le
      (massNonneg (u r) (shift ((a-b)/n) v w r) (w r)))
    unfold energyCost at h₁ ⊢
    linarith only [h₁,h₂]
  rcases le_total x (max (-1) y) with hle | hle
  · linarith only [hle,hd0]
  · linarith only [hK,hd0,mul_nonneg hd0 (sub_nonneg.mpr hle)]

/-- A variational maximum at each frequency suffices. The correction to
azimuthal velocity gives continuity without identifying pressure spaces. -/
theorem crossing {A R : ℝ} {s : ℂ} (hR : 0 < R) (h81 : R ≤ 81)
    (ha : a ∈ Icc (0:ℝ) A) (hA : A ≤ 9) (hn : 1 ≤ (n:ℝ)) (hn' : (n:ℝ)^2 ≤ 100)
    (hmax : ∀ b ∈ Icc (0:ℝ) A, ∃ y, EnergyEigen b n y ∧
      ∀ u v w, EnergyTrial b n u v w →
        IntervalIntegrable (energyCost b n y u v w) volume 0 1 →
        0 ≤ ∫ r in (0:ℝ)..1, energyCost b n y u v w r)
    (hstart : ∀ x ∈ Icc (-1/2000:ℝ) (1-578/100/81), ¬ EnergyEigen 0 n x)
    (hline : ∀ b ∈ Icc (0:ℝ) A, ¬ EnergyEigen b n (-1/2000))
    (he : RadialEigen R a n s) : s.re < -1/2000 := by
  classical
  let T (b : ℝ) := if hb : b ∈ Icc (0:ℝ) A then Classical.choose (hmax b hb) else 0
  have hT (b : ℝ) (hb : b ∈ Icc (0:ℝ) A) : EnergyEigen b n (T b) ∧
      ∀ u v w, EnergyTrial b n u v w →
        IntervalIntegrable (energyCost b n (T b) u v w) volume 0 1 →
        0 ≤ ∫ r in (0:ℝ)..1, energyCost b n (T b) u v w r := by
    unfold T
    rw [dif_pos hb]
    exact Classical.choose_spec (hmax b hb)
  let f (b : ℝ) := max (-1) (T b)
  have hsub : Icc (0:ℝ) a ⊆ Icc 0 A := Icc_subset_Icc_right ha.2
  have hnear (x : ℝ) (hx : x ∈ Icc (0:ℝ) a) (y : ℝ) (hy : y ∈ Icc (0:ℝ) a)
      (hd : |x-y| ≤ 1) : f x ≤ f y + 4000*|x-y| :=
    compare_top ⟨hx.1,(hsub hx).2.trans hA⟩ ⟨hy.1,(hsub hy).2.trans hA⟩ hn hn' hd
      (hT x (hsub hx)).1 (hT y (hsub hy)).1 (hT y (hsub hy)).2
  have hc : ContinuousOn f (Icc 0 a) := by
    apply Metric.continuousOn_iff.mpr
    intro y hy ε hε
    refine ⟨min 1 (ε/4000),lt_min zero_lt_one (by positivity),?_⟩
    intro x hx hdist
    rw [Real.dist_eq, lt_min_iff] at hdist
    rw [Real.dist_eq, abs_lt]
    have h₁ := hnear x hx y hy hdist.1.le
    have h₂ := hnear y hy x hx (by rw [abs_sub_comm]; exact hdist.1.le)
    rw [abs_sub_comm y] at h₂
    constructor <;> linarith only [h₁,h₂,hdist.2]
  have h0 := (hT 0 (hsub (left_mem_Icc.mpr ha.1))).1
  have hf0 : f 0 < -1/2000 := by
    refine max_lt (by norm_num) ?_
    exact lt_of_not_ge fun h => hstart _ ⟨h,(balance h0).1⟩ h0
  have hf : f a < -1/2000 := by
    by_contra! hf
    obtain ⟨b,hb,heq⟩ := intermediate_value_Icc ha.1 hc
      (show (-1/2000:ℝ) ∈ Icc (f 0) (f a) from ⟨hf0.le,hf⟩)
    have hval : T b = -1/2000 := by
      unfold f at heq
      rcases le_total (-1) (T b) with h | h
      · rwa [max_eq_right h] at heq
      · rw [max_eq_left h] at heq
        norm_num at heq
    exact hline b (hsub hb) (hval ▸ (hT b (hsub hb)).1)
  exact lt_of_le_of_lt ((flow_comparison hR h81 he (hT a ha).2).trans (le_max_right _ _)) hf

end Pipeflow.EnergyMargin
