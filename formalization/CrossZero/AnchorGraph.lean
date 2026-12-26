module

public import CrossZero.AnchorWindow

@[expose] public section

/-! Eliminate the physical drift by the true closing equation. The
independent small coordinates are h/c, the ramified time and b/c. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}

def raw (u : Space) (d : ℝ) : Foot :=
  (((u.1,1),(-1,u.2.2),(0,d)),u.2.1)

def G (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :=
  closing w c v f.L g.L

def residual (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (z : Space × ℝ) :=
  G f g (raw z.1 z.2)

structure Graph (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (σ : Space → ℝ) : Prop where
  zero : σ 0 = 0
  smooth : ContDiffAt ℝ 1 σ 0
  eqn : ∀ᶠ p in 𝓝 0, G f g (raw p (σ p)) = 0
  unique : ∀ᶠ z : Space × ℝ in 𝓝 (0,0), G f g (raw z.1 z.2) = 0 ↔ σ z.1 = z.2

lemma graph (f : Shot w c v 1 J) (g : Shot w c v (-1) J) : ∃ σ, Graph f g σ := by
  have j := peak_joined f g
  have hc : ContDiffAt ℝ 1 (residual f g) (0,0) :=
    j.smooth.comp (0,0) (f := fun z : Space × ℝ => raw z.1 z.2)
      (by unfold raw;fun_prop)
  have he : residual f g (0,0) = 0 := (j.face.self_of_nhds rfl).trans (zero_mul _)
  have hu : HasDerivAt (fun d : ℝ => raw 0 d) verticalDir 0 := by
    exact ((hasDerivAt_const _ ((0,1) : Plane)).prodMk
      ((hasDerivAt_const _ ((-1,0) : Plane)).prodMk
        ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _)))).prodMk
          (hasDerivAt_const _ (0:ℝ))
  have hd : HasDerivAt (fun d : ℝ => residual f g (0,d)) (driftD (G f g) (ref 1,0)) 0 :=
    (j.smooth.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _ hu rfl
  obtain ⟨τ,h₀,h₁,h₂,h₃⟩ := Saddle.implicit_finite (n := 1) le_rfl hc he hd j.positive.ne'
  exact ⟨τ,h₀,h₁,h₂,h₃⟩

def view (c h t β δ : ℝ) : Zoom := (h/c,((1,1),(-1,β),(0,δ)),t)
def input (c h : ℝ) (x : Plane) : Space := (h/c,x.1,h/c*x.2)

lemma zoom_view (c h t β δ : ℝ) :
    zoom (view c h t β δ) = raw (input c h (t,β)) δ := by
  simp [zoom,view,Settings.stretch,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,
    Settings.δ,raw,input]

lemma field_view (hc : 0 < c) (h t β δ : ℝ) :
    UpperArc.field c (view c h t β δ) = chosen (anchor h) (h*β) δ := by
  simp [UpperArc.field,view,Settings.actual,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,
    Settings.δ,chosen,anchor,mul_div_cancel₀ _ hc.ne']

lemma scale_view (hc : 0 < c) (h t β δ : ℝ) :
    scaleD c (view c h t β δ) = h^2 := by
  simp [scaleD,view,mul_div_cancel₀ _ hc.ne']

end CrossZero.Cusp.Anchor
