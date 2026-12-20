/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphRellich
import Pipeflow.ModalExistRotation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Closedness of the space of pressure gradients, including frequency zero. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal Filter Set Complex
open scoped Topology ContDiff

/-- For a closed linear relation with compact first components on the unit ball,
the second projection is closed. Normalize orthogonally to the kernel before
passing to a convergent subsequence. -/
lemma range_closed {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Submodule ℂ (E × F)) (ha : IsClosed (A : Set (E × F)))
    (K : Set E) (hk : IsCompact K)
    (hu : ∀ x y, (x,y) ∈ A → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x ∈ K) :
    IsClosed {y | ∃ x, (x,y) ∈ A} := by
  let N := A.comap (LinearMap.inl ℂ E F)
  have hn : IsClosed (N : Set E) :=
    ha.preimage (show Continuous (fun x : E => (x, (0 : F))) by fun_prop)
  letI := hn.completeSpace_coe
  rw [← isSeqClosed_iff_isClosed]
  intro y z hy hz
  have hx (n) : ∃ x ∈ Nᗮ, (x,y n) ∈ A := by
    obtain ⟨x,hx⟩ := hy n
    refine ⟨_, Submodule.sub_starProjection_mem_orthogonal (K := N) x, ?_⟩
    have h : (N.starProjection x, (0 : F)) ∈ A := N.starProjection_apply_mem x
    simpa using A.sub_mem hx h
  choose x hN hA using hx
  let c (n : ℕ) := (1 + ‖x n‖ + ‖y n‖)⁻¹
  let X (n : ℕ) := (c n : ℂ) • x n
  let Y (n : ℕ) := (c n : ℂ) • y n
  have hc (n) : 0 < c n := by unfold c; positivity
  have hm (n) : (X n,Y n) ∈ A := A.smul_mem (c n : ℂ) (hA n)
  have he (n) : c n + ‖X n‖ + ‖Y n‖ = 1 := by
    simp only [X, Y, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc n)]
    rw [show c n + c n * ‖x n‖ + c n * ‖y n‖ = c n * (1 + ‖x n‖ + ‖y n‖) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have hb (n) : (c n, X n) ∈ Icc (0 : ℝ) 1 ×ˢ K := by
    have h := he n
    have h₁ := hc n
    have h₂ := norm_nonneg (X n)
    have h₃ := norm_nonneg (Y n)
    exact ⟨⟨h₁.le, by linarith⟩,hu _ _ (hm n) (by linarith) (by linarith)⟩
  obtain ⟨⟨d,p⟩, _, f, hf, hl⟩ := (isCompact_Icc.prod hk).tendsto_subseq hb
  have hd : Tendsto (c ∘ f) atTop (𝓝 d) := hl.fst_nhds
  have hp : Tendsto (X ∘ f) atTop (𝓝 p) := hl.snd_nhds
  have hg : Tendsto (Y ∘ f) atTop (𝓝 ((d : ℂ) • z)) :=
    (continuous_ofReal.continuousAt.tendsto.comp hd).smul (hz.comp hf.tendsto_atTop)
  have hm' : (p, (d : ℂ) • z) ∈ A := ha.mem_of_tendsto (hp.prodMk_nhds hg)
    (Eventually.of_forall fun n => hm (f n))
  have hd' : (d : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_smul] at hm'
    have hp' : p ∈ Nᗮ := N.isClosed_orthogonal.mem_of_tendsto hp
      (Eventually.of_forall fun n => Nᗮ.smul_mem _ (hN (f n)))
    have hp0 : p = 0 := inner_self_eq_zero.mp ((N.mem_orthogonal p).mp hp' p hm')
    have he' : d + ‖p‖ + ‖(d : ℂ) • z‖ = 1 :=
      tendsto_nhds_unique_of_eventuallyEq ((hd.add hp.norm).add hg.norm) tendsto_const_nhds
        (Eventually.of_forall fun n => he (f n))
    simp [ofReal_eq_zero.mp h, hp0] at he'
  refine ⟨(d : ℂ)⁻¹ • p, ?_⟩
  simpa only [Prod.smul_mk, inv_smul_smul₀ hd'] using A.smul_mem (d : ℂ)⁻¹ hm'

def gradGraph (a : ℝ) : Submodule ℂ (DiscScalar × Vel) where
  carrier := {v | (∀ i : Fin 2, DiscD False i v.1 (v.2 i.castSucc)) ∧
    v.2 2 = (I * a) • v.1}
  zero_mem' := ⟨fun _ => Graph.weak_zero, by simp⟩
  add_mem' := fun {_ _} h k => ⟨fun i => Graph.weak_add (h.1 i) (k.1 i), by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, h.2, k.2, smul_add]⟩
  smul_mem' := fun c _ h => ⟨fun i => Graph.weak_smul c (h.1 i), by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, h.2, smul_comm c (I * a)]⟩

lemma gradGraph_closed (a : ℝ) : IsClosed (gradGraph a : Set (DiscScalar × Vel)) := by
  change IsClosed {v : DiscScalar × Vel | (∀ i : Fin 2, DiscD False i v.1 (v.2 i.castSucc)) ∧
    v.2 2 = (I * a) • v.1}
  simp only [setOf_and, setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    apply Graph.weak_closed
    · exact continuous_fst
    · exact (atComp i.castSucc).continuous.comp continuous_snd
  · apply isClosed_eq
    · exact (atComp 2).continuous.comp continuous_snd
    · exact (continuous_const (y := I * a)).smul continuous_fst

def gradients (a : ℝ) : Submodule ℂ Vel := (gradGraph a).map (LinearMap.snd ℂ _ _)

lemma mem_gradients {a : ℝ} {G : Vel} : G ∈ gradients a ↔
    ∃ p : DiscScalar, (∀ i : Fin 2, DiscD False i p (G i.castSucc)) ∧ G 2 = (I * a) • p := by
  constructor
  · rintro ⟨⟨p,G⟩,h,rfl⟩
    exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    exact ⟨(p,G),h,rfl⟩

/-- Use H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Theorem 9.16 at exponent two, with the equivalent max norm on weak jets. -/
lemma gradients_closed
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (a : ℝ) : IsClosed (gradients a : Set Vel) := by
  obtain ⟨F,hF,e,hr⟩ := Graph.discSmooth
  obtain ⟨K,hK,h⟩ := rellich 2 unitDisc Graph.discBounded ⟨F,hF.of_le (by simp),e,hr⟩
  have he : (gradients a : Set Vel) = {G | ∃ p, (p,G) ∈ gradGraph a} :=
    Set.ext fun _ => mem_gradients
  rw [he]
  apply range_closed _ (gradGraph_closed a) K hK
  intro p G hg hp hG
  exact h p (fun i => G i.castSucc) hp (fun i => (PiLp.norm_apply_le G _).trans hG)
    (fun i φ hd hk hs => hg.1 i φ hd hk (Or.inr hs))

end Pipeflow.FourierPipe
