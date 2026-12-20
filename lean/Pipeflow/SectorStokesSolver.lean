/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraph

/-! # The shifted Stokes inverse on one angular sector -/

noncomputable section
namespace Pipeflow.Graph
open Complex Modal
open scoped InnerProductSpace Ring

variable {n : ℤ} {a : ℝ}

/-- At zero axial frequency keep the pressure correction in the principal
operator. At nonzero frequency the axial pressure gradient fixes the constant. -/
def stokesLower (n : ℤ) (a : ℝ) : Data →L[ℂ] Data :=
  (-(1 + (a : ℂ)^2)) • mass + (-(I * a)) • mixed + if a = 0 then 0 else gauge n

lemma stokesLower_mem (a : ℝ) (x : domain n) : stokesLower n a (low n x) ∈ target n := by
  have hm := mode_iff.mp x.property.1
  have hq : mixed (low n x) ∈ target n :=
    ⟨axial_mode hm.2.2.2 hm.2.2.1, fun i => weak_interior (x.property.2.1 i 2)⟩
  refine (target n).add_mem ((target n).add_mem ((target n).smul_mem _ (mass_mem x))
    ((target n).smul_mem _ hq)) ?_
  split
  · exact (target n).zero_mem
  refine ⟨?_, fun i => corr_weak n (prs x) i⟩
  change ModeType n 0 (correction n (prs x))
  simp [mode_iff, corr_mode]

lemma stokesLower_data (a : ℝ) (x : domain n) :
    stokesLower n a (low n x) =
    ((-(1 + (a : ℂ)^2)) • vel x + (-(I * a)) • Graph.axial (prs x),
      (-(I * a)) • vel x 2 + (if a = 0 then 0 else correction n (prs x)),
      (-(I * a)) • (fun i => du x i 2)) := by
  have hg : (if a = 0 then (0 : Data →L[ℂ] Data) else gauge n) (low n x) =
      (0, if a = 0 then 0 else correction n (prs x), 0) := by
    split <;> rfl
  rw [stokesLower, add_apply, hg]
  change (-(1 + (a : ℂ)^2)) • (vel x, (0 : DiscScalar × Grad)) +
    (-(I * a)) • (Graph.axial (prs x), vel x 2, fun i => du x i 2) +
    (0, if a = 0 then 0 else correction n (prs x), 0) = _
  simp

lemma stokes_div (x : domain n)
    (h : du x 0 0 + du x 1 1 + correction n (prs x) =
      (-(I * a)) • vel x 2 + (if a = 0 then 0 else correction n (prs x))) :
    du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 ∧ (a = 0 → total (prs x) = 0) := by
  by_cases ha : a = 0
  · rw [if_pos ha, ha, ofReal_zero, mul_zero, neg_zero, zero_smul, zero_add] at h
    have ht : total (prs x) = 0 := by
      by_cases hn : n = 0
      · have he := congrArg total h
        rw [map_add, map_add, total_deriv (x.property.2.1 0 0), total_deriv (x.property.2.1 1 1),
          zero_add, zero_add, correction, if_pos hn, ContinuousLinearMap.smulRight_apply,
          map_smul, smul_eq_mul, map_zero] at he
        exact (mul_eq_zero.mp he).resolve_right total_ne
      · exact total_nonaxis hn (mode_iff.mp x.property.1).2.2.2
    rw [correction_of_total ht, add_zero] at h
    exact ⟨by simpa [ha] using h, fun _ => ht⟩
  · rw [if_neg ha, add_left_inj] at h
    exact ⟨h, fun e => (ha e).elim⟩

lemma stokes_balance (x : domain n) {f : DiscVector}
    (h : principal n x = stokesLower n a (low n x) + (f, 0)) :
    f = (1 + (a : ℂ)^2) • vel x - lap x + press a x ∧
    du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 ∧ (a = 0 → total (prs x) = 0) := by
  rw [stokesLower_data] at h
  have hd := congrArg (fun y : Data => y.2.1) h
  simp only [Prod.snd_add, add_zero] at hd
  refine ⟨?_, stokes_div x hd⟩
  have he : planar (dp x) - lap x =
      (-(1 + (a : ℂ)^2)) • vel x + (-(I * a)) • Graph.axial (prs x) + f :=
    congrArg Prod.fst h
  rw [neg_smul, neg_smul] at he
  unfold press
  rw [show f = (planar (dp x) - lap x) - (-((1 + (a : ℂ)^2) • vel x) -
      (I * a) • Graph.axial (prs x)) by rw [he]; abel]
  abel

lemma positive_shift {u l p : Vel}
    (he : (0 : Vel) = ((↑(1 + a^2 : ℝ) : ℂ)) • u - l + p)
    (hl : (⟪l,u⟫_ℂ).re ≤ 0) (hp : ⟪p,u⟫_ℂ = 0) : u = 0 := by
  have h := congrArg (fun v : Vel => (⟪v,u⟫_ℂ).re) he
  rw [inner_zero_left, zero_re, inner_add_left, hp, add_zero, inner_sub_left,
    inner_smul_left, conj_ofReal, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, real_self] at h
  by_contra hu
  have ht := mul_pos (show 0 < 1 + a^2 by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hu))
  linarith only [ht, h, hl]

section
variable (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
  ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
include ibp

lemma stokes_kernel (x : domain n)
    (h : principal n x = stokesLower n a (low n x)) : principal n x = 0 := by
  obtain ⟨he, hd, _⟩ := stokes_balance (a := a) x (f := 0) (by rw [h]; exact (add_zero _).symm)
  have hu : vel x = 0 := by
    apply (map_eq_zero_iff toVel toVel.injective).mp
    refine positive_shift (a := a) ?_ (lap_pair_nonpos ibp x) (press_pair ibp x hd)
    push_cast
    rw [← map_smul, ← map_sub, ← map_add, ← he, map_zero]
  obtain ⟨hd', hdd⟩ := zero_velocity x hu
  rw [h]
  by_cases ha : a = 0
  · rw [stokesLower_data, hu, ha]
    simp
  · have hp : prs x = 0 := by
      simp only [hu, smul_zero, lap, hdd, Pi.zero_apply, add_zero, sub_zero, zero_add] at he
      have hz : (0 : DiscScalar) = 0 + (I * a) • prs x := congrFun he 2
      rw [zero_add] at hz
      exact (smul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ha))
    have hx : low n x = 0 := by
      change (vel x, prs x, fun i => du x i 2) = (0 : Data)
      rw [hu, hp, hd']
      rfl
    rw [hx, map_zero]

/-- Fredholm inversion in the full graph norm, including the pressure. -/
lemma stokes_inverse (a : ℝ) (hl : IsCompactOperator (low n))
    (hb : ∀ y : target n, ∃! x : domain n, principal n x = y) :
    ∃ U : target n →L[ℂ] domain n, ∀ y : target n,
      principal n (U y) = stokesLower n a (low n (U y)) + y.val := by
  obtain ⟨S,hS⟩ := inverse_on (principal n) (target n) hb
  let T := lift S (stokesLower n a) (stokesLower_mem a)
  have hi : IsUnit (1 - T) := by
    by_contra h
    obtain ⟨x,hx,he⟩ := (compact_fixed_iff (lift_compact S _ (stokesLower_mem a) hl)).mpr h
    let b : target n := ⟨_, stokesLower_mem a x⟩
    have hz := stokes_kernel ibp (a := a) x ((hS b x).mp he)
    exact hx (((hS 0 x).mpr hz).symm.trans (map_zero S))
  let U := (1 - T)⁻¹ʳ.comp S
  refine ⟨U, fun y => ?_⟩
  have he : U y - T (U y) = S y :=
    congrArg (fun A : domain n →L[ℂ] domain n => A (S y)) (Ring.mul_inverse_cancel _ hi)
  let b : target n := ⟨_, stokesLower_mem a (U y)⟩
  apply (hS (b + y) (U y)).mp
  rw [map_add, ← he]
  change T (U y) + (U y - T (U y)) = U y
  abel

end
end Pipeflow.Graph
