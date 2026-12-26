module

public import CrossZero.AfterProfile
public import CrossZero.DoubleFrontAxis

@[expose] public section

/-! Right-hand motion in the common clock. Positivity of the
tag precisely enforces both the radial and angular conditions. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {b : Chart K (8+1)} {g : Sector c κ}
variable {d : g.Timing}
namespace Profile
variable (h : Profile g b a e v)

def tag (g : Sector c κ) (a : ℝ) (x : Family) := T a x.2*g.B (x.1,1+a)
def rate (x : Family) := (1-x.2)^2*h.unit.rate x
def logRate (x : Family) := log (h.rate x)
def change (x : Family) := M x.2*lastD h.logRate x

lemma valid (h : Box g a e) : 1+a ∈ Icc (bound κ) (high κ) ∧
    1+a ∈ Icc (start κ) (high κ) := by
  obtain ⟨U,hU,ha,_⟩ := h.extent
  have hp := h.pos
  unfold bound high start
  exact ⟨⟨by linarith [hU.small],by linarith [hU.small]⟩,
    ⟨by linarith [hU.small],by linarith [hU.small]⟩⟩

lemma tag0 (h : Box g a e) (t : ℝ) : tag g a (baseP,t) = 0 := by
  rw [tag,g.toFactor.shut ⟨by linarith [h.pos],(valid h).1.2⟩,mul_zero]

lemma tag_c (h : Box g a e) : ContDiffAt ℝ 16 (tag g a) (hub e) :=
  ((T_c a h.below 16).comp (hub e) (f := Prod.snd) contDiffAt_snd).mul
    (g.smooth.contDiffAt.comp (hub e) (f := fun x : Family => (x.1,1+a))
      (contDiffAt_fst.prodMk contDiffAt_const))

lemma tag_live (h : Box g a e) : ∀ᶠ x in 𝓝 (hub e), 0 < tag g a x →
    x.2 ∈ Ioo (0:ℝ) 1 ∧ T a x.2 ∈ Ioc 0 κ ∧ 0 < g.B (x.1,1+a) := by
  obtain ⟨U,hU,_,hv⟩ := h.extent
  filter_upwards [continuousAt_fst.eventually g.good,
    continuousAt_snd.eventually (gt_mem_nhds h.below),
    continuousAt_snd.eventually ((T_d a h.below).continuousAt.eventually (gt_mem_nhds hv))]
    with x hg hl ht hp
  have hh := pos_of_mul_pos_left hp (hg.nonneg (valid h).2)
  refine ⟨⟨pos_of_mul_pos_left hh (A_pos h.pos hl).le,hl⟩,
    ⟨hh,ht.le.trans hU.small⟩,pos_of_mul_pos_right hp hh.le⟩

lemma rate_c : ContDiffAt ℝ 9 h.rate (hub e) :=
  ((contDiffAt_const.sub contDiffAt_snd).pow 2).mul h.unit.rate_c
lemma rate_pos : 0 < h.rate (hub e) :=
  mul_pos (sq_pos_of_pos (sub_pos.mpr h.box.below)) h.unit.rising
lemma log_c : ContDiffAt ℝ 9 h.logRate (hub e) := h.rate_c.log h.rate_pos.ne'
lemma change_c : ContDiffAt ℝ 8 h.change (hub e) :=
  (contDiffAt_snd.mul ((contDiffAt_const.sub contDiffAt_snd).pow 2)).mul
    (lastD_smooth (n := 8) h.log_c)

lemma motion : ∀ᶠ x in 𝓝 (hub e), x.2 ∈ Ioo (0:ℝ) 1 →
    0 < h.unit.L x ∧ Motion M (fun t => h.unit.L (x.1,t)) (fun t => h.rate (x.1,t)) x.2 ∧
      HasDerivAt (fun t => log (h.rate (x.1,t))) (h.change x/M x.2) x.2 := by
  filter_upwards [h.unit.motion,h.log_c.eventually (by simp)] with x hx hh ht
  obtain ⟨hp,hm,_⟩ := hx ht.1
  have hv := sq_pos_of_pos (sub_pos.mpr ht.2)
  have hu : 0 < M x.2 := mul_pos ht.1 hv
  refine ⟨hp,⟨hu,mul_pos hv hm.speed,hm.deriv.congr_deriv ?_⟩,?_⟩
  · change h.unit.L x*h.unit.rate x/x.2 = h.unit.L x*h.rate x/M x.2
    have he := ht.1
    have hh' := sub_pos.mpr ht.2
    unfold rate M
    field_simp
  rw [change,mul_div_cancel_left₀ _ hu.ne']
  exact lastD_eq (n := 8) hh

def patch (d : g.Timing) (hc : 0 < c) : Patch d b v e where
  tag := tag g a
  R := h.unit.L
  M := fun x => M x.2
  J := h.rate
  H := h.change
  tc := (tag_c h.box).of_le (by norm_num)
  rc := h.unit.L_c
  jc := h.rate_c
  hc := h.change_c
  zero := tag0 h.box _
  label := mul_nonneg h.box.lo h.pos.le
  law := by
    have hf : Tendsto (fun x : Family => (x.1,tag g a x)) (𝓝 (hub e)) (𝓝 mark) := by
      have he := (continuousAt_fst.prodMk (tag_c h.box).continuousAt).tendsto
      rw [show tag g a (hub e) = 0 from tag0 h.box e] at he
      exact he
    filter_upwards [tag_live h.box,h.motion,h.moves,hf.eventually (d.go hc)]
      with x ht hm hq hg hp
    obtain ⟨ht,hu,_⟩ := ht hp
    obtain ⟨h₃,h₄,h₅⟩ := hm ht
    refine ⟨h₃,?_,h₄,h₅,fun hh => (hg hh hp _ hu _ (valid h.box).1 rfl).2.join (hq hh ht.1)⟩
    exact ((T_rate a ht).mul_const (g.B (x.1,1+a))).congr_deriv (by unfold tag;ring)

end Profile
end CrossZero.UpperArc.Double.After
