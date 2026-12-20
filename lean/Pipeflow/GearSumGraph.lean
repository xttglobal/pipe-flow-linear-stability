/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The maximal graph on a Hilbert direct sum -/

noncomputable section
namespace Pipeflow.GearSum

variable {ι : Type} {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, NormedSpace ℂ (H i)] (A : ∀ i, Submodule ℂ (H i × H i))

/-- Require both the input and output to be square summable. -/
def graph : Submodule ℂ (lp H 2 × lp H 2) where
  carrier := {p | ∀ i, (p.1 i, p.2 i) ∈ A i}
  zero_mem' i := (A i).zero_mem
  add_mem' hp hq i := (A i).add_mem (hp i) (hq i)
  smul_mem' c _ hp i := (A i).smul_mem c (hp i)

theorem singleValued (ha : ∀ i g, (0,g) ∈ A i → g = 0) :
    ∀ g, (0,g) ∈ graph A → g = 0 := by
  intro g hg
  exact lp.ext (funext fun i => ha i _ (hg i))

/-- Each single coordinate lies in the closed domain span by coordinate density.
Finite partial sums then converge to the desired vector. -/
theorem dense (hd : ∀ i, Dense {u | ∃ g, (u,g) ∈ A i}) :
    Dense {u | ∃ g, (u,g) ∈ graph A} := by
  classical
  let D : Submodule ℂ (lp H 2) :=
    { carrier := {u | ∃ g, (u,g) ∈ graph A}
      zero_mem' := ⟨0, (graph A).zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨g,hg⟩ ⟨k,hk⟩
        exact ⟨g+k, (graph A).add_mem hg hk⟩
      smul_mem' := by
        rintro c _ ⟨g,hg⟩
        exact ⟨c • g, (graph A).smul_mem c hg⟩ }
  have hs (i : ι) (x : H i) : lp.single (E := H) 2 i x ∈ D.topologicalClosure := by
    refine (hd i).induction (P := fun y => lp.single (E := H) 2 i y ∈ D.topologicalClosure)
      ?_ (D.isClosed_topologicalClosure.preimage (lp.isometry_single i).continuous) x
    rintro y ⟨g,hg⟩
    refine D.le_topologicalClosure ⟨lp.single (E := H) 2 i g, ?_⟩
    intro j
    change (lp.single (E := H) 2 i y j, lp.single (E := H) 2 i g j) ∈ A j
    by_cases h : j = i
    · subst j
      simpa only [lp.single_apply_self] using hg
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h]
      exact (A j).zero_mem
  intro x
  exact D.isClosed_topologicalClosure.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
    (Filter.Eventually.of_forall fun s => D.topologicalClosure.sum_mem fun i _ => hs i (x i))

theorem dissipative (hdiss : ∀ i (z : ℂ), 1 < z.re → ∀ u g, (u,g) ∈ A i →
    (z.re - 1) * ‖u‖ ≤ ‖z • u - g‖) :
    ∀ z : ℂ, 1 < z.re → ∀ u g, (u,g) ∈ graph A → (z.re - 1) * ‖u‖ ≤ ‖z • u - g‖ := by
  intro z hz u g h
  have hc := sub_nonneg.mpr hz.le
  rw [← Complex.norm_of_nonneg hc, ← norm_smul]
  refine lp.norm_mono (by norm_num) (fun i => ?_)
  change ‖((z.re - 1 : ℝ) : ℂ) • u i‖ ≤ ‖z • u i - g i‖
  rw [norm_smul, Complex.norm_of_nonneg hc]
  exact hdiss i z hz _ _ (h i)

variable {ω B : ℝ}

/-- The same inverse bound gives square summability of the coordinate solutions. -/
theorem onto (hB : 0 ≤ B)
    (hr : ∀ i (z : ℂ), ω ≤ z.re → ∀ f, ∃ u, (u,z • u - f) ∈ A i)
    (hb : ∀ i (z : ℂ), ω ≤ z.re → ∀ u g, (u,g) ∈ A i → ‖u‖ ≤ B * ‖z • u - g‖) :
    ∀ z : ℂ, ω ≤ z.re → ∀ f, ∃ u, (u,z • u - f) ∈ graph A := by
  intro z hz f
  choose u hu using fun i => hr i z hz (f i)
  have hm : Memℓp u 2 := by
    refine (lp.memℓp ((B : ℂ) • f)).mono' fun i => ?_
    change ‖u i‖ ≤ ‖(B : ℂ) • f i‖
    rw [norm_smul, Complex.norm_of_nonneg hB]
    simpa only [sub_sub_cancel] using hb i z hz _ _ (hu i)
  exact ⟨⟨u,hm⟩, fun i => hu i⟩

theorem bound (hB : 0 ≤ B)
    (hb : ∀ i (z : ℂ), ω ≤ z.re → ∀ u g, (u,g) ∈ A i → ‖u‖ ≤ B * ‖z • u - g‖) :
    ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ graph A → ‖u‖ ≤ B * ‖z • u - g‖ := by
  intro z hz u g h
  rw [← Complex.norm_of_nonneg hB, ← norm_smul]
  refine lp.norm_mono (by norm_num) (fun i => ?_)
  change ‖u i‖ ≤ ‖(B : ℂ) • (z • u i - g i)‖
  rw [norm_smul, Complex.norm_of_nonneg hB]
  exact hb i z hz _ _ (h i)

end Pipeflow.GearSum
