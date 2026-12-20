/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialBase

/-! # Scalar distributions on an axial cell -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Filter Set Complex
open scoped ContDiff Topology

namespace Time
def wrap (L : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, φ (x + n • L)

lemma repeat_periodic (L : ℝ) (φ : ℝ → ℂ) :
    Function.Periodic (wrap L φ) (L) := by
  intro x
  unfold wrap
  have he := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => φ (x + n • L))
  simpa only [Equiv.coe_addRight,add_one_zsmul,add_comm (_ • _) (L : ℝ),add_assoc]
    using he

variable {L : ℝ} {φ : ℝ → ℂ}

lemma shift_mem (h : 0 < L) (hs : tsupport φ ⊆ Ioo 0 L)
    (x : ℝ) (n : ℤ) (hn : φ (x + n • L) ≠ 0) :
    0 < x / L + n ∧ x / L + n < 1 := by
  have ht := (hs (subset_tsupport φ hn))
  simp only [mem_Ioo,zsmul_eq_mul] at ht
  rw [show x / L + n = (x + n * L) / L by field_simp]
  exact ⟨div_pos ht.1 h,(div_lt_one h).mpr ht.2⟩

lemma repeat_eq (h : 0 < L) (hs : tsupport φ ⊆ Ioo 0 L)
    {x : ℝ} (hx : x ∈ Ioo 0 L) : wrap L φ x = φ x := by
  unfold wrap
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    by_contra hne
    have ht := shift_mem h hs x n hne
    have hb := div_pos hx.1 h
    have he := (div_lt_one h).mpr hx.2
    have hn' : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith,by linarith⟩
    have hn'' : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hn'
    omega

lemma repeat_smooth (h : 0 < L) (hs : tsupport φ ⊆ Ioo 0 L)
    (hd : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (wrap L φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let m := ⌊x / L⌋
  let s := Finset.Icc (-m-1) (-m+1)
  have hh : Continuous (fun y : ℝ => y / L) := by fun_prop
  have hn : ∀ᶠ y in 𝓝 x, (m : ℝ) - 1 < y / L ∧ y / L < m + 1 :=
    hh.continuousAt.eventually (Ioo_mem_nhds
      (lt_of_lt_of_le (sub_lt_self _ one_pos) (Int.floor_le _)) (Int.lt_floor_add_one _))
  have he : wrap L φ =ᶠ[𝓝 x] fun y => ∑ n ∈ s, φ (y + n • L) := by
    filter_upwards [hn] with y hy
    apply tsum_eq_sum
    intro n hns
    by_contra hne
    have ht := shift_mem h hs y n hne
    have hb : -(m : ℝ) - 1 < n ∧ (n : ℝ) < -m + 2 := ⟨by linarith, by linarith⟩
    have hb' : -m - 1 < n ∧ n < -m + 2 := by exact_mod_cast hb
    exact hns (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact ContDiffAt.sum fun n _ => hd.contDiffAt.comp x (contDiffAt_id.add contDiffAt_const)


def inside : Pipe → Set ℝ
  | .infinite => univ
  | .periodic L _ => Ioo 0 L

lemma inside_open (P : Pipe) : IsOpen (inside P) := by
  cases P
  · exact isOpen_univ
  · exact isOpen_Ioo

lemma inside_ae (P : Pipe) : ∀ᵐ x ∂timeMeasure P, x ∈ inside P := by
  cases P with
  | infinite => exact Eventually.of_forall (fun _ => mem_univ _)
  | periodic L h =>
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae
      (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])] with x hx hn using
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hn),hx.2⟩

lemma admissible {P : Pipe} (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ inside P) :
    ∃ ψ, timeTest P ψ ∧ ψ =ᵐ[timeMeasure P] φ := by
  cases P with
  | infinite => exact ⟨φ,⟨hd,hk⟩,EventuallyEq.rfl⟩
  | periodic L h =>
    exact ⟨wrap L φ,⟨repeat_smooth h hs hd,repeat_periodic _ _⟩,
      (inside_ae _).mono fun _ hx => repeat_eq h hs hx⟩

lemma detect {P : Pipe} {f g : Lp ℂ 2 (timeMeasure P)}
    (h : ∀ η, timeTest P η → (∫ t, η t * f t ∂timeMeasure P) =
      -∫ t, η t * g t ∂timeMeasure P) : f = -g := by
  letI : IsLocallyFiniteMeasure (timeMeasure P) := by cases P <;> unfold timeMeasure <;> infer_instance
  have hi := (Lp.memLp (f+g)).locallyIntegrable (by norm_num)
  apply eq_neg_of_add_eq_zero_left
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hz : ∀ᵐ x ∂timeMeasure P, x ∈ inside P → (f+g) x = 0 := by
    apply (inside_open P).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrableOn _)
    intro η hd hk hs
    let e := Complex.ofReal ∘ η
    have he : ContDiff ℝ ∞ e := ofRealCLM.contDiff.comp hd
    have hK : HasCompactSupport e := hk.comp_left ofReal_zero
    obtain ⟨ψ,hψ,heq⟩ := admissible he hK ((tsupport_comp_subset ofReal_zero η).trans hs)
    have hm : MemLp ψ 2 (timeMeasure P) := (he.continuous.memLp_of_hasCompactSupport hK).ae_eq heq.symm
    calc
      _ = ∫ t, (ψ t * f t + ψ t * g t) ∂timeMeasure P := by
        apply integral_congr_ae
        filter_upwards [heq,Lp.coeFn_add f g] with t ht hfg
        rw [ht,hfg, Pi.add_apply, Complex.real_smul, mul_add]
        rfl
      _ = 0 := by
        erw [integral_add (hm.integrable_mul (Lp.memLp f)) (hm.integrable_mul (Lp.memLp g)),
          h ψ hψ, neg_add_cancel]
  filter_upwards [hz,inside_ae P] with x hx hmem using hx hmem

end Time
end Pipeflow.FourierPipe
