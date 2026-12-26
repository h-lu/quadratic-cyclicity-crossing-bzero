module

public import CrossZero.AnchorGraph

@[expose] public section

/-! Same-field coordinates on the graph of the drift, with x = (t,β).
The comparison and its Q derivative always have physical scale one. -/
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

def pack (c : ℝ) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  view c h x.1 x.2 (σ (input c h x))

def X (c : ℝ) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  raw (input c h x) (σ (input c h x))

def P (c : ℝ) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  chosen (anchor h) (h*x.2) (σ (input c h x))

def Q (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  f.top (X c σ h x)

def eqD (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  (P c σ h x).D 1 (Q f σ h x)

def score (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  deriv ((P c σ h x).D 1) (Q f σ h x)

def A (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (h : ℝ) :=
  balance w c v (h^2) f.L g.L (peakU f g)

lemma pack_zoom (c : ℝ) (σ : Space → ℝ) (h : ℝ) (x : Plane) :
    zoom (pack c σ h x) = X c σ h x := zoom_view ..

lemma pack_field (hc : 0 < c) (σ : Space → ℝ) (h : ℝ) (x : Plane) :
    UpperArc.field c (pack c σ h x) = P c σ h x := field_view hc ..

lemma pack_scale (hc : 0 < c) (σ : Space → ℝ) (h : ℝ) (x : Plane) :
    scaleD c (pack c σ h x) = h^2 := scale_view hc ..

lemma X_actual (hc : 0 < c) (σ : Space → ℝ) (h : ℝ) (x : Plane) :
    (X c σ h x).1.actual c = P c σ h x := by
  rw [← pack_zoom,actual_zoom,pack_field hc]

lemma pack_D (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (x : Plane) :
    scaledD f (pack c σ h x) = h^2 * eqD f σ h x := by
  rw [scaledD,pack_field f.exit.scale,pack_scale f.exit.scale,pack_zoom,Params.D_factor];rfl

lemma input_c (c h : ℝ) : ContDiff ℝ 1 (input c h) := by unfold input;fun_prop

lemma raw_c : ContDiff ℝ 1 (fun z : Space × ℝ => raw z.1 z.2) := by unfold raw;fun_prop

lemma X_c (hs : ContDiffAt ℝ 1 σ (input c h x)) : ContDiffAt ℝ 1 (X c σ h) x :=
  raw_c.contDiffAt.comp x (f := fun y => (input c h y,σ (input c h y)))
    ((input_c c h).contDiffAt.prodMk (hs.comp _ (input_c c h).contDiffAt))

lemma P_c (hs : ContDiffAt ℝ 1 σ (input c h x)) : ContDiffAt ℝ 1 (P c σ h) x :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
    ((contDiffAt_const.mul contDiffAt_snd).prodMk (hs.comp _ (input_c c h).contDiffAt))))

lemma anchor_near : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ b δ, Realization.Row (chosen (anchor h) b δ) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with h hh b δ
  have hk := neg_lt_zero.mpr (sq_pos_of_pos hh.1)
  have hb := Bstar_neg (by nlinarith [hh.1,hh.2] : 0 < 1+4*(-h^2)) hk
  exact ⟨hh.1,hb,by change bound 0 (-h^2) h = 3; rw [bound,ite_eq_left ⟨hh.1.ne',hk,hb⟩]⟩

end CrossZero.Cusp.Anchor
