/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.UniformResolvent
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Maps.Proper.Basic

/-! # Lower bounds for the forced disc equations

Use the distance from (frequency, zero) to the graph of possible relative
residuals. This avoids selecting a pressure or an inverse continuously.
The complex parameter is allowed to range over a compact set at once.
-/

noncomputable section
namespace Pipeflow
open MeasureTheory Set Metric

/-- Inhomogeneous version of the Cartesian equations in `Eigen`.
The forcing is on the right of the resolvent equation. -/
def ForcedMode (R a : ℝ) (n : ℤ) (z : ℂ) (u f : DiscVector) : Prop :=
  ∃ (p : DiscScalar) (d : Fin 2 → DiscVector) (dd : Fin 2 → Fin 2 → DiscVector)
    (dp : Fin 2 → DiscScalar),
    ModeType n u p ∧
    (∀ i j, DiscD True i (u j) (d i j)) ∧
    (∀ i k j, DiscD False k (d i j) (dd i k j)) ∧
    (∀ i, DiscD False i p (dp i)) ∧
    ∀ᵐ x ∂discMeasure,
      let s := z + Complex.I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
      let W := (x 0 : ℂ)*u 0 x + (x 1 : ℂ)*u 1 x
      let G : Fin 3 → ℂ := ![dp 0 x, dp 1 x, Complex.I * a * p x]
      d 0 0 x + d 1 1 x + Complex.I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, s * u j x - (if j = 2 then 2 * W else 0) + G j =
        (dd 0 0 j x + dd 1 1 j x - (a : ℂ)^2 * u j x) / R + f j x

lemma ForcedMode.eigen {R a : ℝ} {n : ℤ} {z : ℂ} {u : DiscVector}
    (h : ForcedMode R a n z u 0) (hu : u ≠ 0) : Eigen R a n z := by
  obtain ⟨p,d,dd,dp,hm,hd,hdd,hp,he⟩ := h
  refine ⟨u,p,d,dd,dp,hu,hm,hd,hdd,hp,?_⟩
  filter_upwards [he, Lp.coeFn_zero ℂ 2 discMeasure] with x hx hx0
  exact ⟨hx.1, fun j => by simpa only [Pi.zero_apply, hx0, add_zero] using hx.2 j⟩

/-- The Hilbert sum of the three scalar L² norms. -/
def discSize (u : DiscVector) : ℝ := ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : Fin 3 => DiscScalar))‖

lemma discSize_nonneg (u : DiscVector) : 0 ≤ discSize u := norm_nonneg _

lemma discSize_pos {u : DiscVector} (hu : u ≠ 0) : 0 < discSize u :=
  norm_pos_iff.mpr (fun h => hu ((WithLp.toLp_eq_zero _).mp h))

/-- Coordinates are axial frequency, relative residual, and spectral parameter. -/
def modeResiduals (R : ℝ) (n : ℤ) : Set ((ℝ × ℝ) × ℂ) :=
  {q | ∃ u f, ForcedMode R q.1.1 n q.2 u f ∧ u ≠ 0 ∧ q.1.2 = discSize f / discSize u}

private lemma large_frequency_buffer {a t : ℝ} {n : ℤ} (hat : |a - t| < 1) :
    dissipation a n ≤ 2 * dissipation t n + 2 := by
  unfold dissipation
  have h := sq_lt_sq.mpr (show |a - t| < |(1 : ℝ)| by simpa using hat)
  nlinarith only [h, sq_nonneg (a - 2*t),
    le_max_left (578/100 : ℝ) (((n.natAbs : ℝ)-1)^2)]

private lemma floor_le_dissipation (a : ℝ) (n : ℤ) : 0 ≤ dissipation a n - 578/100 := by
  unfold dissipation
  linarith only [sq_nonneg a, le_max_left (578/100 : ℝ) (((n.natAbs : ℝ)-1)^2)]

/-- A single residual bound on a compact part of the spectral half-plane.
The numerical range uses only angular and axial derivatives. Subtracting
the fixed floor in `dissipation` avoids any estimate of a Bessel zero.
The input `hlimit` concerns normalized approximate modes away from the
pressure degeneracy. -/
theorem compactModeResidual {R b ω : ℝ} (hR : 0 < R) (hbω : b < ω)
    (hb : ∀ a n z, Eigen R a n z → z.re ≤ b)
    (hnum : ∀ n, ∀ q ∈ modeResiduals R n,
      q.2.re - 1 + (dissipation q.1.1 n - 578/100) / R ≤ q.1.2)
    (hzero : ∀ q ∈ modeResiduals R 0, q.2.re - b - |q.1.1| ≤ q.1.2)
    (hlimit : ∀ a n z, n ≠ 0 ∨ a ≠ 0 → ((a, 0), z) ∈ closure (modeResiduals R n) →
      ∃ u, u ≠ 0 ∧ ForcedMode R a n z u 0)
    {K : Set ℂ} (hK : IsCompact K) (hω : ∀ z ∈ K, ω ≤ z.re) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, ∀ q ∈ modeResiduals R n, q.2 ∈ K → 1 ≤ B * q.1.2 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := fun n => {p : (ℝ × ℝ) × K | (p.1, p.2.val) ∈ modeResiduals R n}
  let S := fun n => insert ((0,1) : ℝ × ℝ) (Prod.fst '' A n)
  have hS : ∀ n, (S n).Nonempty := fun n => insert_nonempty _ _
  let D := fun (a : ℝ) n => infDist (a, (0 : ℝ)) (S n)
  have hpos : ∀ a n, n ≠ 0 ∨ a ≠ 0 → 0 < D a n := by
    intro a n h
    apply (infDist_pos_iff_notMem_closure (hS n)).mp
    intro hm
    simp only [S, Set.insert_eq, closure_union, closure_singleton, mem_union,
      mem_singleton_iff, Prod.mk.injEq, zero_ne_one,
      and_false, false_or] at hm
    obtain ⟨⟨p,z⟩, hp, he⟩ := isClosedMap_fst_of_compactSpace.closure_image_subset (A n) hm
    change p = (a,0) at he
    subst p
    have hc : Continuous (fun q : (ℝ × ℝ) × K => (q.1, q.2.val)) :=
      continuous_fst.prodMk continuous_snd.subtype_val
    have hx : ((a, 0), z.val) ∈ closure (modeResiduals R n) :=
      (show MapsTo (fun q : (ℝ × ℝ) × K => (q.1, q.2.val)) (A n) (modeResiduals R n)
        from fun _ hx => hx).closure hc hp
    obtain ⟨u, hu, hf⟩ := hlimit a n z.val h hx
    exact hbω.not_ge ((hω _ z.property).trans (hb _ _ _ (hf.eigen hu)))
  let d := min 1 ((ω - b) / 2)
  have hd : 0 < d := lt_min one_pos (half_pos (sub_pos.mpr hbω))
  have hs : ∀ a : ℝ, |a| ≤ d / 2 → d / 2 ≤ D a 0 := by
    intro a ha
    apply (le_infDist (hS 0)).mpr
    rintro _ (rfl | ⟨⟨⟨t,r⟩,z⟩, hz, rfl⟩)
    · simp only [Prod.dist_eq, dist_zero_left, Real.norm_eq_abs, abs_one]
      exact le_max_of_le_right ((half_le_self hd.le).trans (min_le_left _ _))
    simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg]
    have hr : z.val.re - b - |t| ≤ r := hzero ((t,r),z.val) hz
    have ht : |t| ≤ |a - t| + |a| := by
      simpa only [sub_add_cancel, abs_sub_comm t a] using abs_add_le (t - a) a
    linarith only [hr, ht, ha, hω _ z.property,
      show d ≤ (ω-b)/2 from min_le_right _ _, hd, le_abs_self r,
      le_max_left |a-t| |r|, le_max_right |a-t| |r|]
  let v : ℂ := ↑(2 - (2 * ((2 - ω) * R + 578/100) + 2) / R)
  have hh : ∀ a n, 2 - v.re ≤ dissipation a n / R → 1 ≤ D a n := by
    intro a n h
    apply (le_infDist (hS n)).mpr
    rintro _ (rfl | ⟨⟨⟨t,r⟩,z⟩, hz, rfl⟩)
    · simp [Prod.dist_eq]
    simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg]
    rcases le_or_gt 1 |a-t| with hl | hl
    · exact le_max_of_le_left hl
    apply le_max_of_le_right
    apply le_trans _ (le_abs_self _)
    simp only [v, Complex.ofReal_re, sub_sub_cancel] at h
    have ha := (div_le_div_iff_of_pos_right hR).mp h
    have ht : 2 - ω ≤ (dissipation t n - 578/100) / R := (le_div_iff₀ hR).mpr (by
      linarith only [ha, large_frequency_buffer (n := n) hl])
    have hr : z.val.re - 1 + (dissipation t n - 578/100) / R ≤ r := hnum n ((t,r),z.val) hz
    linarith only [ht, hr, hω _ z.property]
  obtain ⟨B, hB, hbound⟩ := uniformResolvent (z := v) (F := fun a n => 1 / D a n) hR hd
    (fun a n h => by simpa using one_div_le_one_div_of_le one_pos (hh a n h))
    (fun a h => by
      rw [show 2 / d = 1 / (d / 2) by rw [div_div_eq_mul_div, one_mul]]
      exact one_div_le_one_div_of_le (half_pos hd) (hs a h))
    (fun n => continuousOn_const.div
      (((continuous_infDist_pt (S n)).comp (continuous_id.prodMk continuous_const)).continuousOn)
      (fun a h => (hpos a n h).ne'))
  refine ⟨B, hB, ?_⟩
  rintro n ⟨⟨a,r⟩,z⟩ hq hz
  have hr : 0 ≤ r := by
    obtain ⟨u,f,_,_,he⟩ := hq
    change r = discSize f / discSize u at he
    rw [he]
    exact div_nonneg (discSize_nonneg _) (discSize_nonneg _)
  have hD : 0 < D a n := by
    by_cases h : n ≠ 0 ∨ a ≠ 0
    · exact hpos a n h
    push Not at h
    rw [h.1, h.2]
    exact (half_pos hd).trans_le (hs 0 (by simpa using (half_pos hd).le))
  have hmem : (a,r) ∈ S n := Or.inr ⟨((a,r), ⟨z,hz⟩), hq, rfl⟩
  have hDr : D a n ≤ r := by
    simpa only [dist_prod_same_left, dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hr] using
      (infDist_le_dist_of_mem (x := (a,(0:ℝ))) hmem)
  exact ((div_le_iff₀ hD).mp (hbound a n)).trans
    (mul_le_mul_of_nonneg_left hDr (zero_le_one.trans hB))


/-- The imaginary numerical range bound puts all small residuals in a
single compact set. -/
theorem halfPlaneModes {R b ω : ℝ} (hR : 0 < R) (hbω : b < ω)
    (hb : ∀ a n z, Eigen R a n z → z.re ≤ b)
    (hnum : ∀ n, ∀ q ∈ modeResiduals R n,
      q.2.re - 1 + (dissipation q.1.1 n - 578/100) / R ≤ q.1.2 ∧
      |q.2.im| - |q.1.1| - 1 ≤ q.1.2)
    (hzero : ∀ q ∈ modeResiduals R 0, q.2.re - b - |q.1.1| ≤ q.1.2)
    (hlimit : ∀ a n z, n ≠ 0 ∨ a ≠ 0 → ((a, 0), z) ∈ closure (modeResiduals R n) →
      ∃ u, u ≠ 0 ∧ ForcedMode R a n z u 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ℂ, ω ≤ z.re → ∀ a n u f,
      ForcedMode R a n z u f → discSize u ≤ B * discSize f := by
  let K := closedBall (0 : ℂ) (|ω| + (2 - ω)*R + 5) ∩ {z : ℂ | ω ≤ z.re}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨B, hB, hbound⟩ := compactModeResidual hR hbω hb
    (fun n q hq => (hnum n q hq).1) hzero hlimit hK (fun _ h => h.2)
  refine ⟨B, hB, ?_⟩
  intro z hz a n u f hf
  have hB0 := zero_le_one.trans hB
  by_cases hu : u = 0
  · simpa [hu, discSize] using mul_nonneg hB0 (discSize_nonneg f)
  let r := discSize f / discSize u
  have hq : ((a,r),z) ∈ modeResiduals R n := ⟨u,f,hf,hu,rfl⟩
  have hr : 1 ≤ B * r := by
    rcases le_or_gt 1 r with h | h
    · exact one_le_mul_of_one_le_of_one_le hB h
    apply hbound n _ hq
    refine ⟨?_, hz⟩
    rw [mem_closedBall, dist_zero_right]
    have hn : z.re - 1 + (dissipation a n - 578/100) / R ≤ r ∧ |z.im| - |a| - 1 ≤ r := hnum _ _ hq
    have hd : dissipation a n - 578/100 ≤ (2 - ω)*R :=
      (div_le_iff₀ hR).mp (by linarith only [hn.1, h, hz])
    have ha : |a| ≤ (2 - ω)*R + 1 := by
      unfold dissipation at hd
      nlinarith only [hd, sq_nonneg (|a| - 1), sq_abs a, sq_nonneg a,
        le_max_left (578/100 : ℝ) (((n.natAbs : ℝ)-1)^2)]
    have hre : |z.re| ≤ |ω| + 2 := by
      have hpos := div_nonneg (floor_le_dissipation a n) hR.le
      exact abs_le.mpr ⟨by linarith only [hz, neg_le_abs ω],
        by linarith only [hn.1, hpos, h, abs_nonneg ω]⟩
    linarith only [Complex.norm_le_abs_re_add_abs_im z, hre, ha, hn.2, h]
  rw [show r = _ from (rfl : r = discSize f / discSize u), ← mul_div_assoc] at hr
  simpa only [one_mul] using (le_div_iff₀ (discSize_pos hu)).mp hr

/-- The real part of the forced numerical range also gives the
dissipativity estimate needed for generation. -/
theorem dissipativeModes {R : ℝ} (hR : 0 < R)
    (hnum : ∀ n, ∀ q ∈ modeResiduals R n,
      q.2.re - 1 + (dissipation q.1.1 n - 578/100) / R ≤ q.1.2)
    (z : ℂ) (a : ℝ) (n : ℤ) (u f : DiscVector) (hf : ForcedMode R a n z u f) :
    (z.re - 1) * discSize u ≤ discSize f := by
  by_cases hu : u = 0
  · simp [hu, discSize]
  apply (le_div_iff₀ (discSize_pos hu)).mp
  exact le_trans (le_add_of_nonneg_right (div_nonneg (floor_le_dissipation a n) hR.le))
    (hnum n ((a,discSize f / discSize u),z) ⟨u,f,hf,hu,rfl⟩)

end Pipeflow
