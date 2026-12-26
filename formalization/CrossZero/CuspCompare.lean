module

public import CrossZero.CuspCoordinates

@[expose] public section

/-! A common test in both terminal charts. The sign statement is
also used off the triple-root locus when counting the anchor fibre. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ} {Y R U : Foot → ℝ}

variable {H : Foot → ℝ}

def Falling (G A : Foot → ℝ) (x : Foot) : Prop :=
  0 < driftD G x ∧ 0 < paramD G 1 x ∧ DifferentiableAt ℝ G x ∧
    ∃ e < (0:ℝ), HasDerivAt (A ∘ slide x (bend G x)) e 0

structure Passage (b : Chart K (n+1)) (c : ℝ) (Y R : Foot → ℝ) (z : Zoom) : Prop where
  left : b.OpenPath c (withFoot Y z)
  right : b.OpenPath c (withFoot R (revZ z))

lemma Passage.pos (h : Passage b c Y R z) : 0 < z.1 := h.left.1

structure Estimate (W : Weight b (N+1)) (c v : ℝ) (Y R U : Foot → ℝ)
    (F : Filter ι) (Z : ι → Zoom) : Prop where
  passage : ∀ᶠ i in F, Passage b c Y R (Z i)
  L : ∀ T, Tendsto T F (𝓝 0) → Tendsto (fun i => rel Y (T i) (Z i)) F (𝓝 0)
  R' : ∀ T, Tendsto T F (𝓝 0) → Tendsto (fun i => rel R (T i) (revZ (Z i))) F (𝓝 0)
  upper : ∀ T, Tendsto T F (𝓝 0) → Tiny W c v Y R U Z T F

namespace Estimate
variable (e : Estimate W c v Y R U F Z) (j : Joined W c v p.a p.k Y R)
  (hd : p.δ = 0) (hz : Tendsto Z F (𝓝 (0,p,0)))
include e j hd hz

lemma falling : ∀ᶠ i in F, Falling (closing W c v Y R)
    (balance W c v (scaleD c (Z i)) Y R U) (zoom (Z i)) := by
  have hx := zoom_lim hz hd
  let T := bend (closing W c v Y R) ∘ zoom ∘ Z
  have ht : Tendsto T F (𝓝 0) := j.tangent.comp hx
  have h₁ := change j.left hd hz ht j.L j.L₀ (e.L T ht)
    (e.passage.mono fun _ h => h.left)
  have h₂ : Change W c v R (revZ ∘ Z) T F :=
    change j.right (show p.flip.δ = 0 by simp [hd]) (rev_lim hz) ht j.R' j.R₀
      (e.R' T ht) (e.passage.mono fun _ h => h.right)
  filter_upwards [balance_change h₁ h₂ (e.passage.mono fun _ h => h.pos) (e.upper T ht),
    hx.eventually j.regular] with i hi h
  exact ⟨h.1,h.2.1,h.2.2,hi⟩

lemma rank (ht : ∀ᶠ i in F, CompareAt c (scaleD c (Z i)) H (closing W c v Y R)
    (balance W c v (scaleD c (Z i)) Y R U) (zoom (Z i))) :
    ∀ᶠ i in F, Rank (base (UpperArc.field c (Z i)))
      (vars (UpperArc.field c (Z i)) (H (zoom (Z i)))) := by
  filter_upwards [e.falling j hd hz,ht,e.passage] with i ⟨h₁,h₂,h₃,h₄⟩ hh hp
  rw [← actual_zoom]
  exact hh.rank (pow_pos (mul_pos j.left.exit.scale hp.pos) 2).ne' h₃ h₂ h₁ h₄

end Estimate
end CrossZero.Cusp
