module

public import CrossZero.AfterAdmission

@[expose] public section

/-! At reciprocal parameter zero both reduced speeds coincide
exactly, for every field. Division costs one derivative and is
performed only after verifying this identity. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {b : Chart K (8+1)} {g : Sector c κ}
variable {d : g.Timing} {N : ℕ} {w : Weight b (N+1)} {f : Leg w c v 2}
open Center
namespace Profile
variable (h : Profile g b a e v) (d) (hc : 0 < c) (f)

abbrev Point := (ℝ × Settings) × ℝ
def group (z : Zoom) : Point := ((z.1,z.2.1),z.2.2)
def ungroup (y : Point) : Zoom := (y.1.1,y.1.2,y.2)

@[fun_prop] lemma group_c {r : ℕ∞ω} : ContDiff ℝ r group := by unfold group;fun_prop
@[fun_prop] lemma ungroup_c {r : ℕ∞ω} : ContDiff ℝ r ungroup := by unfold ungroup;fun_prop

def form (z : Zoom) := Fiber.divide ((h.patch d hc).numerator f ∘ ungroup) (group z)

lemma edge (r : ℝ) (p : Settings) : (h.patch d hc).numerator f (r,p,0) = 0 := by
  have hy : Patch.focus (r,p,0) = ((p.stretch r).flip,0) := rfl
  simp only [Patch.numerator,sectionN,Patch.left,Patch.right,hy,
    Patch.change,Patch.rate,Patch.L,Patch.clock,patch,tag,T_zero,zero_mul,
    rate,change,M,UnitAt.zero,UnitAt.rate_zero,UnitAt.change_zero,
    _root_.sub_zero,one_pow,one_mul,w.reduced_edge (Nat.succ_pos _),Settings.flip_g,
    sub_self,mul_zero,add_zero]

lemma factor (z : Zoom) : (h.patch d hc).numerator f z = z.2.2 * h.form d f hc z := by
  rw [form,show z.2.2 = (group z).2 from rfl,divide_mul]
  change _ = (h.patch d hc).numerator f z - (h.patch d hc).numerator f (z.1,z.2.1,0)
  rw [h.edge d f hc,_root_.sub_zero]

lemma form_c (hr : Station w c v (-2) 1) (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ContDiffAt ℝ 7 (h.form d f hc) (0,p,e) := by
  have hs := (h.patch d hc).numerator_c f hr hd hk ha
  by_cases he : e = 0
  · subst e
    have hh := hs.comp (((0:ℝ),p),0) (f := ungroup) ungroup_c.contDiffAt
    exact (divide_smooth_zero (n := 6) hh).comp _ (f := group) group_c.contDiffAt
  apply ((hs.div (contDiffAt_snd.snd) he).of_le (by norm_num : (7:ℕ∞ω) ≤ 8)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.snd.eventually (eventually_ne_nhds he)] with z hz
  exact (eq_div_iff hz).mpr ((mul_comm _ _).trans (h.factor d f hc z).symm)

lemma normalize (p : Settings) (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,e), (h.patch d hc).enabled z →
      ∃ q > 0, (h.patch d hc).numerator f z = q*h.form d f hc z := by
  have ht := (Patch.focus_c (n := 1)).continuous.tendsto ((0:ℝ),p,e)
  rw [Patch.focus0 hd hk ha] at ht
  filter_upwards [ht.eventually (tag_live h.box)] with z hz hp
  exact ⟨z.2.2,(hz hp.2.2).1.1,h.factor d f hc z⟩

end Profile
end CrossZero.UpperArc.Double.After
