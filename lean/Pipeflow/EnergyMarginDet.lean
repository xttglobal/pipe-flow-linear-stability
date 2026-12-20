/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginCauchy
import Pipeflow.EnergyMarginMoments

/-! # Necessity of the wall determinant condition -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Set Matrix

/-- The adjoint moment argument only uses convergence of the four
coefficient series. It does not require analytic expansion of the
putative eigenfield or a dimension count at the singular axis. -/
theorem determinant {n : ℕ} {a t : ℝ} (hn : 1 ≤ n)
    (hseries : ∀ j, Summable (fun k => (unitRow n a t j k).a) ∧
      Summable (fun k => (unitRow n a t j k).next) ∧
      Summable (fun k => (unitRow n a t j k).c) ∧
      Summable (fun k => (unitRow n a t j k).d))
    (h : EnergyEigen a (n:ℤ) t) : (wall n a t).det = 0 := by
  obtain ⟨x,y,z,P,U,V,W,hx,hy,hz,hP,hU,hV,hW,hx1,hy1,hz1,hV0,hne,he⟩ := system h
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨![U 1,V 1,2*W 1],traction hx hy hz hU hV hW hx1 hy1 hz1 hne he,?_⟩
  have ex : ∀ k, U 1 = mx n k (sigma a t) (moments n x) (axial n z) (moments n P) := by
    intro k
    have h' := transverse (n := n) (a := a) (t := t) hx hU hP hz hx1
      ((n:ℂ)+1) (-((n:ℂ)+1)) (fun r hr => by
        obtain ⟨e,_,_,_,e',_⟩ := he r hr
        exact ⟨e,by rw [e']; ring⟩) k
    dsimp only at h'
    unfold mx
    linear_combination h'
  have ey : ∀ k, V 1 = my n k (sigma a t) (moments n y) (axial n z) (moments n P) := by
    intro k
    have h' := transverse (n := n) (a := a) (t := t) hy hV hP hz hy1
      ((n:ℂ)-1) ((n:ℂ)-1) (fun r hr =>
        ⟨(he r hr).2.1,(he r hr).2.2.2.2.2.1⟩) k
    dsimp only at h'
    unfold my
    linear_combination h'
  have ez := axial_moment (a := a) (t := t) hn hx hy hz hP hW hz1
    (fun r hr => ⟨(he r hr).2.2.1,(he r hr).2.2.2.2.2.2⟩)
  have ed := divergence_moment (n := n) (a := a) hx hy hz hx1 hy1 (fun r hr => by
    obtain ⟨e₁,e₂,_,e₃,_⟩ := he r hr
    rw [e₁,e₂]
    linear_combination e₃)
  have e₀ := lowest (P := P) (a := a) (t := t) hn hy hV hz hy1 hV0
    (fun r hr => ⟨(he r hr).2.1,(he r hr).2.2.2.2.2.1⟩)
  funext j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hseries j
  have ej := wall_pair hn (Pi.single j 1) e₀ ex ey ez ed
    (mom_bound hx (fun k => n+2*k)) (mom_bound hy (fun k => n+2*k))
    (mom_bound hz (fun k => n+2*k+1)) h₁ h₂ h₃ h₄
  simpa [vecMul,dotProduct,Fin.sum_univ_succ,wall,unitRow,add_assoc] using ej

end Pipeflow.EnergyMargin
