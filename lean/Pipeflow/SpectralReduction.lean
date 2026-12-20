/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SpectralEdge
import Pipeflow.Crossing
import Pipeflow.UniformGap
import Mathlib.Tactic.Positivity

/-! # Reduction to actual neutral eigenvalues

The low-frequency estimate need only hold in one small rectangle.
The compactness argument at a fixed Reynolds number avoids the singular
pressure block at zero axial frequency.
-/
noncomputable section
namespace Pipeflow
open Filter Set

/-- Lower bound on the Dirichlet quotient from the three Cartesian orders.
The constant 5.78 is below the first Dirichlet eigenvalue of the disc. -/
def dissipation (α : ℝ) (n : ℤ) : ℝ :=
  α ^ 2 + max (578 / 100) (((n.natAbs : ℝ) - 1) ^ 2)

lemma dissipation_nonneg (α : ℝ) (n : ℤ) : 0 ≤ dissipation α n :=
  add_nonneg (sq_nonneg _) (le_max_of_le_right (sq_nonneg _))

lemma largeDissipation {R a : ℝ} {n : ℤ} {N : ℕ} (hR : 0 < R)
    (hN : 2 * R + 2 ≤ (N : ℝ)) (h : 2 * R + 2 ≤ |a| ∨ N ≤ n.natAbs) :
    2 * R ≤ dissipation a n := by
  unfold dissipation
  have h := h.imp_right (fun hn => hN.trans (Nat.cast_le.mpr hn))
  have hmax := le_max_right (578 / 100 : ℝ) (((n.natAbs : ℝ) - 1) ^ 2)
  rcases h with ha | hn
  · have hx : 2 * R ≤ a ^ 2 := by
      nlinarith only [sq_nonneg (|a| - 1), sq_abs a, hR, ha]
    linarith only [hx, hmax, sq_nonneg ((n.natAbs : ℝ) - 1)]
  · nlinarith only [hR, hn, hmax, sq_nonneg (a), sq_nonneg ((n.natAbs : ℝ) - 2)]

lemma eigenNorm {s : ℂ} {a A : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 1)
    (him : |s.im| ≤ |a| + 1) (ha : |a| ≤ A) : ‖s‖ ≤ A + 2 := by
  have hr : |s.re| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
  linarith [Complex.norm_le_abs_re_add_abs_im s]

lemma fixedClosed {R a : ℝ} {n : ℤ}
    (hc : IsClosed {q : ℝ × ℂ | q.1 ∈ Icc R R ∧ Eigen q.1 a n q.2}) :
    IsClosed {s | Eigen R a n s} := by
  have ht := hc.preimage (show Continuous (fun z : ℂ => (R,z)) from
    continuous_const.prodMk continuous_id)
  simpa [Set.preimage, Set.mem_Icc] using ht

/-- A nonnegative eigenvalue at a fixed frequency would give a first
neutral mode, even when eigenvalues are multiple. -/
theorem negativeOfNoNeutral
    (hnum : ∀ R : ℝ, 0 < R → ∀ a n s, Eigen R a n s →
      s.re ≤ 1 - dissipation a n / R ∧ |s.im| ≤ |a| + 1)
    (hzero : ∀ R : ℝ, 0 < R → ∀ n s, Eigen R 0 n s → s.re < 0)
    (hgraph : ∀ a n r R, 0 < r →
      IsClosed {q : ℝ × ℂ | q.1 ∈ Icc r R ∧ Eigen q.1 a n q.2})
    (hpersist : ∀ r : ℝ, 1 < r → ∀ a n s, Eigen r a n s → 0 < s.re →
      ∀ᶠ t in nhds r, ∃ z : ℂ, Eigen t a n z ∧ 0 < z.re)
    (hneutral : ∀ r : ℝ, 1 < r → ∀ a n s, 0 < |a| → Eigen r a n s → s.re = 0 → False)
    (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℤ) (s : ℂ) (hs : Eigen R a n s) :
    s.re < 0 := by
  have hbase : ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ a n s, Eigen R a n s → s.re < 0 := by
    intro r hr hr1 a n s hs
    have hd : 1 < dissipation a n / r := (one_lt_div hr).mpr (by
      unfold dissipation
      linarith only [hr1, sq_nonneg a, le_max_left (578/100 : ℝ) (((n.natAbs : ℝ)-1)^2)])
    linarith only [hd, (hnum r hr a n s hs).1]
  rcases le_total R 1 with h | h
  · exact hbase R hR h a n s hs
  by_cases ha : a = 0
  · subst a
    exact hzero R hR n s hs
  by_contra! hlo
  have hb : ∀ r ∈ Icc 1 R, ∀ z, Eigen r a n z → 0 ≤ z.re → ‖z‖ ≤ |a| + 2 := by
    intro r hr z hz hz0
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    obtain ⟨hhi, hi⟩ := hnum r hr0 a n z hz
    exact eigenNorm (by linarith) (hhi.trans (sub_le_self _
      (div_nonneg (dissipation_nonneg _ _) hr0.le))) hi le_rfl
  obtain ⟨r, hr, z, hz, he⟩ := firstNeutral (E := fun t => Eigen t a n)
    h (by positivity : 0 ≤ |a| + 2) (hbase 1 (by norm_num) le_rfl a n) hb
    (hgraph a n 1 R (by norm_num)) (fun t ht => hpersist t ht.1 a n) ⟨s, hs, hlo⟩
  exact hneutral r hr.1 a n z (abs_pos.mpr ha) hz he

/-- Uniformity over all real axial and integral angular frequencies. -/
theorem uniformSpectralEdge {R : ℝ} (hR : 0 < R)
    (hne : ∀ a n, ∃ s, Eigen R a n s)
    (hfixed : ∀ a n, IsClosed {s | Eigen R a n s})
    (hnum : ∀ a n s, Eigen R a n s →
      s.re ≤ 1 - dissipation a n / R ∧ |s.im| ≤ |a| + 1)
    (hneg : ∀ a n s, Eigen R a n s → s.re < 0)
    (hsmall : ∀ a s, Eigen R a 0 s → s.re ≤ |a| - 578/100 / R)
    (hclosed : ∀ δ : ℝ, 0 < δ → ∀ n,
      IsClosed {q : ℝ × ℂ | (n ≠ 0 ∨ δ ≤ |q.1|) ∧ Eigen R q.1 n q.2}) :
    (∀ a n, IsGreatest (modalParts R a n) (m R a n)) ∧
    IsLUB (fibreBounds R) (M R) ∧ M R < 0 := by
  let δ := 1 / R
  have hd : 0 < δ := by unfold δ; positivity
  have hbasic : ∀ a n s, Eigen R a n s → s.re ≤ 1 ∧ |s.im| ≤ |a| + 1 := by
    intro a n s hs
    obtain ⟨hr, hi⟩ := hnum a n s hs
    exact ⟨hr.trans (sub_le_self _ (div_nonneg (dissipation_nonneg _ _) hR.le)), hi⟩
  have hmax := fun a n => modalMaximum (hne a n) (hfixed a n) (hbasic a n)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R + 2)
  have hlarge : ∀ a n s, Eigen R a n s → 2 * R + 2 ≤ |a| ∨ N ≤ n.natAbs →
      s.re ≤ -1 := by
    intro a n s hs ha
    have hD := (le_div_iff₀ hR).mpr (largeDissipation hR hN.le ha)
    linarith only [hD, (hnum a n s hs).1]
  obtain ⟨b, hb, hgap⟩ := uniformGap (E := Eigen R) (B := (2 * R + 2) + 2)
    hd hd hneg
    (fun a n s hs hn ha => by
      subst n
      unfold δ at ha ⊢
      have hh := hsmall a s hs
      have hcomp : 2 / R ≤ 578 / 100 / R :=
        div_le_div_of_nonneg_right (by norm_num) hR.le
      rw [show (2:ℝ) / R = 1 / R + 1 / R by rw [← add_div, one_add_one_eq_two]] at hcomp
      linarith only [hh, hcomp, ha]) hlarge
    (fun a n s hs ha hl => eigenNorm hl (hbasic a n s hs).1 (hbasic a n s hs).2 ha)
    (hclosed δ hd)
  exact ⟨hmax, globalEdge hb hmax hgap⟩

end Pipeflow
