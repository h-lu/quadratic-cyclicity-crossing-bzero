module

public import CrossZero.AfterValid

@[expose] public section

/-! The projected normal at the limiting flight is transverse
even at e=0. Thus all small prescribed positive levels occur. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

def coeff (b : Chart K n) (c a e r : ℝ) :=
  (1+footR a e r)/A a r * exp (b.tau (image c a e r))
def normal (b : Chart K n) (c a e r : ℝ) :=
  (T a r-T a e)*coeff b c a e r

lemma rect_image (b : Chart K n) (c a e r : ℝ) :
    (b.rect (image c a e r)).2.2 = normal b c a e r := by
  rw [Chart.rect_eq]
  change (rise a e r-Horizontal.graph b.A (c,atFoot (atLimit (-2) 1,footR a e r))) *
      exp (b.tau (image c a e r)) = _
  rw [Section.graph_limit,_root_.sub_zero,normal,coeff,rise]
  ring

variable (b c)
lemma coeff_pos (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) :
    0 < coeff b c a e e := by
  rw [coeff,footR_eq ha he.2]
  exact mul_pos (div_pos (by linarith [he.1]) (A_pos ha he.2)) (exp_pos _)

lemma coeff_c (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) :
    ContDiffAt ℝ 1 (coeff b c a e) e := by
  have ht := (image_c c ha he 1).comp e (f := fun x => (e,x))
    (contDiffAt_const.prodMk contDiffAt_id)
  exact ((contDiffAt_const.add (footR_c a e he.2 ha 1)).div (A_c a he.2 1) (A_pos ha he.2).ne').mul
    (((b.tau_c.of_le (by simp)).contDiffAt.comp e (f := image c a e) ht).exp)

@[simp] lemma normal0 (a e : ℝ) : normal b c a e e = 0 := by simp [normal]

lemma normal_c (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) :
    ContDiffAt ℝ 1 (normal b c a e) e :=
  ((T_c a he.2 1).sub contDiffAt_const).mul (coeff_c c b ha he)

lemma normal_d (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) :
    0 < deriv (normal b c a e) e := by
  have hd := (((T_d a he.2).sub_const (T a e)).mul
    ((coeff_c c b ha he).differentiableAt (by simp)).hasDerivAt).deriv
  rw [sub_self,zero_mul,add_zero] at hd
  exact hd.trans_gt (mul_pos (div_pos (A_pos ha he.2) (sq_pos_of_pos (sub_pos.mpr he.2)))
    (coeff_pos c b ha he))

variable {b c}
structure Cut (b : Chart K n) (c a e r v : ℝ) : Prop where
  bounds : r ∈ Ioo e (endR a)
  good : ∀ᶠ x in 𝓝 (image c a e r), b.Valid x
  range : ∀ᶠ y : Plane in 𝓝 (e,r), rangeOK b c a y.1 y.2
  value : normal b c a e r = v
  slope : ∃ d > 0, HasDerivAt (normal b c a e) d r

lemma cuts (hp : strip b c) (ha : 0 < a) (he : e ∈ Ico (0:ℝ) (endR a)) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ r, Cut b c a e r v := by
  have hi : e ∈ Ico (0:ℝ) 1 := ⟨he.1,he.2.trans (end_lt ha)⟩
  let f := normal b c a e
  have hc := normal_c c b ha hi
  have hd := normal_d c b ha hi
  have hf : ContDiffAt ℝ 1 (fun y : Plane => f y.2-y.1) (0,e) :=
    (hc.comp (0,e) (f := Prod.snd) contDiffAt_snd).sub contDiffAt_fst
  obtain ⟨r,hr,hs,hv,_⟩ := implicit_finite (n := 1) le_rfl hf (by simp [f])
    (((hc.differentiableAt (by simp)).hasDerivAt).sub_const 0) hd.ne'
  have ht : Tendsto r (𝓝[>] 0) (𝓝 e) := by
    rw [← hr]
    exact hs.continuousAt.continuousWithinAt
  have hu := tendsto_const_nhds (x := e) |>.prodMk_nhds ht
  filter_upwards [ht.eventually (gt_mem_nhds he.2),
    ht.eventually ((coeff_c c b ha hi).continuousAt.eventually (lt_mem_nhds (coeff_pos c b ha hi))),
    hu.eventually (eventually_eventually_nhds.mpr (hp.near ha hi)),
    ht.eventually ((hc.derivWithin (m := 0) le_rfl).continuousAt |>.eventually (lt_mem_nhds hd)),
    hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hl hp' hg hd' he' hv'
  have hh : normal b c a e (r v) = v := sub_eq_zero.mp he'
  have hr' : e < r v := by
    by_contra! hr'
    have hm := (increasing ha).monotoneOn (hr'.trans_lt hi.2) hi.2 hr'
    exact (show 0 < normal b c a e (r v) from hh.trans_gt hv').not_ge
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hp'.le)
  exact ⟨r v,⟨hr',hl⟩,hg.self_of_nhds.1,hg.mono (fun _ h => h.2),hh,
    _,hd',(differentiableAt_of_deriv_ne_zero hd'.ne').hasDerivAt⟩

end CrossZero.UpperArc.Double.After
