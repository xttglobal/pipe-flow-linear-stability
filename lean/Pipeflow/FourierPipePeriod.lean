/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeWeak

/-! Every smooth test of compact support inside the open cell admits an admissible
extension. At a seam only finitely many translates can meet a fixed neighborhood. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Filter Set
open scoped ContDiff Topology

def openCell : Pipe → Set Point
  | .infinite => pipe
  | .periodic L _ => {x ∈ pipe | x 2 ∈ Ioo 0 L}

lemma open_cell (P : Pipe) : IsOpen (openCell P) := by
  have hp : IsOpen pipe :=
    isOpen_lt (by fun_prop : Continuous fun x : Point => x 0 ^ 2 + x 1 ^ 2) continuous_const
  cases P with
  | infinite => exact hp
  | periodic L _ => exact hp.inter (isOpen_Ioo.preimage (continuous_apply 2))

lemma open_cell_subset (P : Pipe) : openCell P ⊆ P.cell := by
  cases P with
  | infinite => exact Subset.rfl
  | periodic L _ => exact fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2⟩

lemma ae_cell (P : Pipe) : ∀ᵐ x ∂P.μ, x ∈ openCell P := by
  cases P with
  | infinite => exact ae_restrict_mem (open_cell .infinite).measurableSet
  | periodic L h =>
    have hm : MeasurableSet (Pipe.periodic L h).cell :=
      (open_cell .infinite).measurableSet.inter (measurableSet_Ico.preimage (measurable_pi_apply 2))
    have hn : ∀ᵐ x : Point ∂volume, x 2 ≠ 0 :=
      Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 2 0
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hn] with x hx he
    exact ⟨hx.1,lt_of_le_of_ne hx.2.1 (Ne.symm he),hx.2.2⟩

def repeatTest (L : ℝ) (φ : Point → ℂ) (x : Point) : ℂ :=
  ∑' n : ℤ, φ (x + n • Pi.single 2 L)

lemma repeat_periodic (L : ℝ) (φ : Point → ℂ) :
    Function.Periodic (repeatTest L φ) (Pi.single 2 L) := by
  intro x
  unfold repeatTest
  have he := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => φ (x + n • Pi.single 2 L))
  simpa only [Equiv.coe_addRight,add_one_zsmul,add_comm (_ • _) (Pi.single 2 L : Point),add_assoc]
    using he

variable {L : ℝ} {φ : Point → ℂ}

lemma shift_mem (h : 0 < L) (hs : tsupport φ ⊆ openCell (.periodic L h))
    (x : Point) (n : ℤ) (hn : φ (x + n • Pi.single 2 L) ≠ 0) :
    0 < x 2 / L + n ∧ x 2 / L + n < 1 := by
  have ht := (hs (subset_tsupport φ hn)).2
  simp only [mem_Ioo,Pi.add_apply,Pi.single_eq_same,zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply] at ht
  rw [show x 2 / L + n = (x 2 + n * L) / L by field_simp]
  exact ⟨div_pos ht.1 h,(div_lt_one h).mpr ht.2⟩

lemma repeat_eq (h : 0 < L) (hs : tsupport φ ⊆ openCell (.periodic L h))
    {x : Point} (hx : x ∈ openCell (.periodic L h)) : repeatTest L φ x = φ x := by
  unfold repeatTest
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn
    by_contra hne
    have ht := shift_mem h hs x n hne
    have hb := div_pos hx.2.1 h
    have he := (div_lt_one h).mpr hx.2.2
    have hn' : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith,by linarith⟩
    have hn'' : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hn'
    omega

lemma repeat_smooth (h : 0 < L) (hs : tsupport φ ⊆ openCell (.periodic L h))
    (hd : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (repeatTest L φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let m := ⌊x 2 / L⌋
  let s := Finset.Icc (-m-1) (-m+1)
  have hh : Continuous (fun y : Point => y 2 / L) := by fun_prop
  have hn : ∀ᶠ y in 𝓝 x, (m : ℝ) - 1 < y 2 / L ∧ y 2 / L < m + 1 :=
    hh.continuousAt.eventually (Ioo_mem_nhds
      (lt_of_lt_of_le (sub_lt_self _ one_pos) (Int.floor_le _)) (Int.lt_floor_add_one _))
  have he : repeatTest L φ =ᶠ[𝓝 x] fun y => ∑ n ∈ s, φ (y + n • Pi.single 2 L) := by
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

lemma extend_test {P : Pipe} (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ openCell P) :
    ∃ ψ, Test P ψ ∧ ∀ x ∈ openCell P, ψ =ᶠ[𝓝 x] φ := by
  cases P with
  | infinite => exact ⟨φ,⟨hd,hk⟩, fun _ _ => EventuallyEq.rfl⟩
  | periodic L h =>
    refine ⟨repeatTest L φ,⟨repeat_smooth h hs hd, repeat_periodic _ _⟩,fun x hx => ?_⟩
    filter_upwards [(open_cell _).mem_nhds hx] with y hy using repeat_eq h hs hy

end Pipeflow.FourierPipe
