module

public import CrossZero.PoleReduction
public import CrossZero.OrientationField

@[expose] public section

/-! Factoring out a positive speed, the slope comparison is the
negative of the endpoint plus a single power times a smooth function. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}

def raise (J : ℕ) (z : Zoom) : Zoom := (z.1,z.2.1,z.2.2^J)
@[fun_prop] lemma raise_c {n : ℕ∞ω} (J : ℕ) : ContDiff ℝ n (raise J) := by unfold raise;fun_prop

lemma raise_base (p : Settings) (hj : 0 < J) : raise J (0,p,0) = (0,p,0) := by
  simp [raise,hj.ne']

def speed (z : Zoom) := f.rate (zoom (raise J z)) -
    scaleD c z*f.reduced (raise J z)*(g.delta (revZ z)-f.change (zoom (raise J z)))
def mixed (z : Zoom) :=
  g.unit (revZ z)*f.reduced (raise J z)/speed f g z - g.shift (revZ z)
def comparison (z : Zoom) := -(g.endpoint (revZ z))+g.powZ (revZ z)*mixed f g z

lemma formula (hr : 0 < z.1) (h : Both f g (zoom z)) (hs : 0 < speed f g z) :
    physicalN f g (scaleD c z) (zoom z) = speed f g z * comparison f g z := by
  have hg : 0 < g.L (zoom (revZ z)) := by rw [revZ_zoom];exact h.gates.right.sign
  have hf : 0 < f.L (zoom (raise J z)) := h.gates.left.sign
  have hu := f.cap_eq (z := raise J z) hr hf
  have hv := g.cap_eq (z := revZ z) hr hg
  rw [revZ_zoom] at hv
  change f.reduced (raise J z) = cap w c v (scaleD c z) (zoom z).1 (f.L (turnY J (zoom z))) at hu
  change g.reduced (revZ z) = cap w c v (scaleD c z) (zoom z).1.flip (g.L (swap (zoom z))) at hv
  rw [physicalN,← hu,← hv,sectionN,g.decompose,comparison,mixed]
  rw [show g.speed (swap (zoom z)) = g.powZ (revZ z)*g.unit (revZ z) by
    rw [Shot.powZ,Shot.unit,revZ_zoom];rfl]
  rw [show g.change (swap (zoom z)) = g.delta (revZ z) by rw [Shot.delta,revZ_zoom],
    show turnY J (zoom z) = zoom (raise J z) from rfl]
  rw [mul_add (speed f g z),mul_left_comm (speed f g z) (g.powZ _),mul_sub (speed f g z),
    mul_div_cancel₀ _ hs.ne']
  unfold speed
  ring

lemma speed_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 6 (speed f g) (0,p,0) ∧ speed f g (0,p,0) = 1 := by
  have hd' : p.flip.δ = 0 := by simp [hd]
  have hg : ContDiffAt ℝ 6 (g.delta ∘ revZ) (0,p,0) := by
    have H : ContDiffAt ℝ 6 g.delta (0,p.flip,0) := by
      have ha' : p.flip.a = -a := by simp [ha]
      subst a
      exact Shot.delta_c hd' hk g
    exact H.comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  obtain ⟨hu,hv,_⟩ := f.smooth_part hd hk ha
  have hr := f.smooth_reduced hd hk ha
  rw [← raise_base p g.power] at hu hv hr
  refine ⟨?_,by simp [speed,raise_base p g.power,scaleD,zoom]⟩
  exact ((hu.of_le (by norm_num)).comp _ (raise_c J).contDiffAt).sub
    (((scaleD_c c).contDiffAt.mul ((hr.of_le (by norm_num)).comp _ (raise_c J).contDiffAt)).mul
      (hg.sub ((hv.of_le (by norm_num)).comp _ (raise_c J).contDiffAt)))

lemma mixed_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 6 (mixed f g) (0,p,0) := by
  have hd' : p.flip.δ = 0 := by simp [hd]
  obtain ⟨hc,hp⟩ := speed_c f g hd hk ha
  have hr := f.smooth_reduced hd hk ha
  rw [← raise_base p g.power] at hr
  subst a
  have hu := (Shot.unit_c hd' hk g).comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have hv := (Shot.shift_c hd' hk g).comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  exact (((hu.of_le (by norm_num)).mul ((hr.of_le (by norm_num)).comp _
    (raise_c J).contDiffAt)).div hc (hp.trans_ne one_ne_zero)).sub (hv.of_le (by norm_num))

lemma sign (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → 0 < z.2.2 →
      (field c z).openTurn (height c J (zoom z)) →
        ∃ e > 0, deriv ((field c z).D 1) (height c J (zoom z)) = e * comparison f g z := by
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,0)
  rw [zoom_tip hd hk ha] at ht
  obtain ⟨hu,hv⟩ := speed_c f g hd hk ha
  filter_upwards [ht.eventually (near f g),ht.eventually (gradient f g),
    hu.continuousAt.eventually (lt_mem_nhds (hv.trans_gt one_pos))] with z hz hg hn hr hm hs ho
  rw [← actual_zoom] at ho ⊢
  have hδ : 0 < scaleD c z := pow_pos (mul_pos f.station.exit.scale hr) _
  obtain ⟨e,he,hh⟩ := hg hm hs ho _ hδ
  rw [formula f g hr (hz hm hs) hn,Params.D_deriv_factor] at hh
  refine ⟨e*speed f g z/scaleD c z,div_pos (mul_pos he hn) hδ,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hδ.ne',mul_comm _ (scaleD c z),hh,mul_assoc]

end CrossZero.UpperArc.Pole
